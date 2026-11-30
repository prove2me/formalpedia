-- Prove2me | Definitions.hex_d1.hex_6d.Def_PropTSP_P3b
-- name    : PropTSP_P3b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:38:08.419604+00:00
-- url     : https://prove2.me/theorems/d16d3dbc-61ee-4b08-b302-b4c851ffc698
-- title:
--   Proportional TSP: assignment dynamic program, part 2
-- statement:
--   Second part of the verified HL implementation of the assignment dynamic program (phase 3) for Theorem 1.1 of Fang–Guo–Lu–Yao. It covers the base-3 odometer passes, the layer invariants, table initialization, and the backtracking macro that recovers the lexicographically least (hence canonical) assignment of any load. The resulting phase-3 specification bounds the clock by $\mathrm{pf}(n)\cdot3^m$.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_8c.hex_f8.Def_PropTSP_P3a
import Definitions.hex_85.hex_11.Def_PropTSP_Base
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
theorem bcode_update (b m : ℕ) (V : ℕ → ℕ) (l x : ℕ) (hl : l < m) :
    bcode b m (Function.update V l x) + V l * b ^ l = bcode b m V + x * b ^ l := by
  unfold bcode
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hl),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hl)]
  have : ∑ y ∈ (Finset.range m).erase l, Function.update V l x y * b ^ y =
      ∑ y ∈ (Finset.range m).erase l, V y * b ^ y := by
    apply Finset.sum_congr rfl; intro y hy
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [this, Function.update_self]; ring
theorem vsum_update (m : ℕ) (V : ℕ → ℕ) (l x : ℕ) (hl : l < m) :
    vsum m (Function.update V l x) + V l = vsum m V + x := by
  have := bcode_update 1 m V l x hl
  simp only [bcode, one_pow, mul_one] at this; exact this
theorem valid_update {m : ℕ} {V : ℕ → ℕ} (hV : Valid m V) {l x : ℕ} (hl : l < m) (hx : x ≤ 2) :
    Valid m (Function.update V l x) := by
  intro i
  by_cases h : i = l
  · subst h; simp only [Function.update_self]; omega
  · rw [Function.update_of_ne h]; exact hV i
theorem bcode3_lt {m : ℕ} {V : ℕ → ℕ} (hV : Valid m V) : bcode 3 m V < 3 ^ m :=
  bcode_lt 3 m (by norm_num) V (fun l hl => by have := (hV l).1 hl; omega)
theorem bcode4_lt {m : ℕ} {V : ℕ → ℕ} (hV : Valid m V) : bcode 4 m V < 4 ^ m :=
  bcode_lt 4 m (by norm_num) V (fun l hl => by have := (hV l).1 hl; omega)
theorem vsum_le {m : ℕ} {V : ℕ → ℕ} (hV : Valid m V) : vsum m V ≤ 2 * m := by
  unfold vsum
  calc ∑ l ∈ Finset.range m, V l ≤ ∑ l ∈ Finset.range m, 2 :=
        Finset.sum_le_sum (fun l hl => (hV l).1 (Finset.mem_range.1 hl))
    _ = 2 * m := by simp [mul_comm]
theorem valid_eq {m : ℕ} {V V' : ℕ → ℕ} (hV : Valid m V) (hV' : Valid m V')
    (h : ∀ l < m, V l = V' l) : V = V' := by
  funext l
  by_cases hl : l < m
  · exact h l hl
  · rw [(hV l).2 (by omega), (hV' l).2 (by omega)]
theorem valid_eq_of_bcode {m b : ℕ} (hb : 3 ≤ b) {V V' : ℕ → ℕ} (hV : Valid m V) (hV' : Valid m V')
    (h : bcode b m V = bcode b m V') : V = V' :=
  valid_eq hV hV' (bcode_inj b m (by omega) V V' (fun l hl => by have := (hV l).1 hl; omega)
    (fun l hl => by have := (hV' l).1 hl; omega) h)
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
def IncInv (σ : HState) (D : ℕ → ℕ) (τ : HState) : Prop :=
  ∃ D', Valid m D' ∧ (∀ l < m, τ.nat (arrAddr 14 l) = D' l) ∧ τ.nat 307 = bcode 4 m D' ∧
    τ.nat 308 = vsum m D' ∧ τ.nat 350 ≤ m ∧ τ.nat 353 = 2 ∧ τ.nat 354 = 0 ∧ τ.nat 351 ≤ 1 ∧
    (τ.nat 351 = 1 → bcode 3 m D' + 3 ^ (τ.nat 350) = bcode 3 m D + 1) ∧
    (τ.nat 351 = 0 → bcode 3 m D' = (bcode 3 m D + 1) % 3 ^ m) ∧
    (∀ a, Out a → (∀ i, a ≠ arrAddr 14 i) → τ.nat a = σ.nat a) ∧
    τ.nat 306 = σ.nat 306 ∧ τ.nat 309 = σ.nat 309 ∧
    τ.clk + 11 * (2 * (m + 1 - τ.nat 350) + τ.nat 351) ≤ σ.clk + 4 + 11 * (2 * (m + 1) + 1)
theorem not_arr14 {a : ℕ} (h : ∀ i, a ≠ arrAddr 14 i) (i : ℕ) : (a = arrAddr 14 i) = False := by
  simp [h i]
theorem incBody_step (σ : HState) (D : ℕ → ℕ) (hF : Fz ρ σ) (hD : Valid m D) (τ : HState)
    (hI : IncInv (m := m) σ D τ) (hc : (Cond.nlt 354 351).eval τ) :
    Sp (ctxOf G w) incBody τ.tick (fun τ' => IncInv (m := m) σ D τ' ∧
      2 * (m + 1 - τ'.nat 350) + τ'.nat 351 < 2 * (m + 1 - τ.nat 350) + τ.nat 351) := by
  obtain ⟨D', hD', h14, h307, h308, h350, h353, h354, h351, hgo1, hgo0, hout, h306, h309, hclk⟩ := hI
  simp only [Cond.eval, h354] at hc
  have hgo : τ.nat 351 = 1 := by omega
  have hFz := hF
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, -, p4, -⟩ := hFz
  have t2 : τ.nat 2 = m := by rw [hout 2 (by left; norm_num) (fun i => by unfold arrAddr; omega), b2]
  have hM : (ctxOf G w).M = Mb n := rfl
  have hn := n_eq ρ
  have hsq := le_sq4 n
  have h4m : 4 ^ m ≤ Bd n := pow4_le_Bd (by nlinarith)
  obtain ⟨i, hi⟩ : ∃ i, τ.nat 350 = i := ⟨_, rfl⟩
  rw [hi] at h350 hgo1 hclk
  unfold incBody
  refine sp_ite (by simp [Cond.wf]) (fun hlt => ?_) (fun hge => ?_)
  · simp only [Cond.eval, tick_nat, t2, hi] at hlt
    have h4i : τ.nat (arrAddr 11 i) = 4 ^ i := by
      rw [hout _ (Out_arr _ _) (fun j e => by have := (arrAddr_inj (by norm_num) (by norm_num)).1 e; omega)]
      have := p4 i hlt; simpa using this
    have hDi := h14 i hlt
    have hDi2 := (hD' i).1 hlt
    refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
    refine sp_gen (fun τ1 => τ1.nat 352 = D' i ∧ τ1.nat 350 = i ∧ τ1.clk = τ.clk + 3 ∧
      ∀ a, a ≠ 352 → τ1.nat a = τ.nat a) ?_ ?_
    · refine ⟨?_, ?_, by simp, fun a ha => by simp [ha]⟩
      · simp only [tick_nat, setN_nat, arr_def, if_true, hi, hDi]
      · simp only [tick_nat, setN_nat, show (350:ℕ) = 352 ↔ False by decide, if_false]; exact hi
    rintro τ1 ⟨e352, e350, eclk, eo⟩
    have e14 : ∀ l < m, τ1.nat (arrAddr 14 l) = D' l := fun l hl => by
      rw [eo _ (by unfold arrAddr; omega), h14 l hl]
    have e11 : τ1.nat (arrAddr 11 i) = 4 ^ i := by rw [eo _ (by unfold arrAddr; omega), h4i]
    have e307 : τ1.nat 307 = bcode 4 m D' := by rw [eo _ (by norm_num), h307]
    have e308 : τ1.nat 308 = vsum m D' := by rw [eo _ (by norm_num), h308]
    refine sp_ite (by simp [Cond.wf]) (fun hcar => ?_) (fun hinc => ?_)
    · 
      simp only [Cond.eval, tick_nat, e352, eo 353 (by norm_num), h353] at hcar
      have hDi' : D' i = 2 := by omega
      have hbu4 := bcode_update 4 m D' i 0 hlt
      have hbu3 := bcode_update 3 m D' i 0 hlt
      have hvu := vsum_update m D' i 0 hlt
      rw [hDi'] at hbu4 hbu3 hvu
      refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
      refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nsub (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nsub (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nsubi (by norm_num) (by norm_num) (by rw [hM]; exact le_Mb (small_le_Bd (by omega))) ?_)
      refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350]; rw [hM]
        have : i + 1 ≤ Mb n := le_Mb (small_le_Bd (by omega))
        omega
      refine ⟨⟨Function.update D' i 0, valid_update hD' hlt (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro l hl
        simp only [tick_nat, setN_nat, arr_def]
        simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, e350]
        by_cases hli : l = i
        · subst hli; simp
        · rw [if_neg hli, Function.update_of_ne hli, e14 l hl]
      · simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, e350, e307, e11]; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350, e308]; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350]; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 353 (by norm_num), h353]
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 354 (by norm_num), h354]
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 351 (by norm_num), hgo]
      · intro _
        simp [arrAddr_ne_small', small_ne_arrAddr, e350]
        have := hgo1 hgo
        rw [pow_succ]; omega
      · intro h0; simp [arrAddr_ne_small', small_ne_arrAddr, eo 351 (by norm_num), hgo] at h0
      · intro a ha hna
        simp [Out_ne ha (x := 350) (by norm_num) (by norm_num) (by norm_num),
          Out_ne ha (x := 308) (by norm_num) (by norm_num) (by norm_num),
          Out_ne ha (x := 307) (by norm_num) (by norm_num) (by norm_num),
          Out_ne ha (x := 357) (by norm_num) (by norm_num) (by norm_num),
          Out_ne ha (x := 356) (by norm_num) (by norm_num) (by norm_num), not_arr14 hna,
          eo a (Out_ne ha (x := 352) (by norm_num) (by norm_num) (by norm_num)), hout a ha hna]
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 306 (by norm_num), h306]
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 309 (by norm_num), h309]
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350, eo 351 (by norm_num), hgo, eclk]
        rw [hgo] at hclk; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350, eo 351 (by norm_num), hgo]; omega
    · 
      simp only [Cond.eval, tick_nat, e352, eo 353 (by norm_num), h353, not_le] at hinc
      have hbu4 := bcode_update 4 m D' i (D' i + 1) hlt
      have hbu3 := bcode_update 3 m D' i (D' i + 1) hlt
      have hvu := vsum_update m D' i (D' i + 1) hlt
      rw [add_mul, one_mul] at hbu4 hbu3
      have hv' := valid_update hD' hlt (x := D' i + 1) (by omega)
      have hlt4 := bcode4_lt hv'
      have hvl := vsum_le hv'
      refine sp_seq (sp_naddi (by norm_num) (by norm_num) ?_ ?_)
      · simp [e352]; rw [hM]
        have : D' i + 1 ≤ Mb n := le_Mb (small_le_Bd (by omega))
        omega
      refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
      · simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, e350, e307, e11]; rw [hM]
        exact le_Mb (le_trans (by omega) h4m)
      refine sp_seq (sp_naddi (by norm_num) (by norm_num) ?_ ?_)
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350, e308]; rw [hM]
        exact le_Mb (small_le_Bd (by omega))
      refine sp_nconst (by norm_num) (by simp) ?_
      refine ⟨⟨Function.update D' i (D' i + 1), hv', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro l hl
        simp only [tick_nat, setN_nat, arr_def]
        simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, e350, e352]
        by_cases hli : l = i
        · subst hli; simp
        · rw [if_neg hli, Function.update_of_ne hli, e14 l hl]
      · simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, e350, e307, e11]; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350, e308]; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350]; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 353 (by norm_num), h353]
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 354 (by norm_num), h354]
      · simp
      · intro h1; simp at h1
      · intro _
        have := hgo1 hgo
        have hlt3 := bcode3_lt hv'
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · intro a ha hna
        simp [Out_ne ha (x := 351) (by norm_num) (by norm_num) (by norm_num),
          Out_ne ha (x := 308) (by norm_num) (by norm_num) (by norm_num),
          Out_ne ha (x := 307) (by norm_num) (by norm_num) (by norm_num),
          Out_ne ha (x := 357) (by norm_num) (by norm_num) (by norm_num), not_arr14 hna,
          Out_ne ha (x := 352) (by norm_num) (by norm_num) (by norm_num),
          eo a (Out_ne ha (x := 352) (by norm_num) (by norm_num) (by norm_num)), hout a ha hna]
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 306 (by norm_num), h306]
      · simp [arrAddr_ne_small', small_ne_arrAddr, eo 309 (by norm_num), h309]
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350, eclk]
        rw [hgo] at hclk; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, e350, hgo, hi]
  · 
    simp only [Cond.eval, tick_nat, t2, hi, not_lt] at hge
    have him : i = m := by omega
    refine sp_nconst (by norm_num) (by simp) ?_
    refine ⟨⟨D', hD', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro l hl; simp [arrAddr_ne_small', small_ne_arrAddr, h14 l hl]
    · simp [h307]
    · simp [h308]
    · simp; omega
    · simp [h353]
    · simp [h354]
    · simp
    · intro h1; simp at h1
    · intro _
      have := hgo1 hgo
      rw [him] at this
      have h3 := bcode3_lt hD
      have h3' := bcode3_lt hD'
      have : bcode 3 m D + 1 = 3 ^ m := by omega
      rw [this, Nat.mod_self]; omega
    · intro a ha hna
      simp [Out_ne ha (x := 351) (by norm_num) (by norm_num) (by norm_num), hout a ha hna]
    · simp [h306]
    · simp [h309]
    · simp [hi, hgo] at hclk ⊢; omega
    · simp [hi, hgo]
theorem inc_spec (σ : HState) (D : ℕ → ℕ) (hF : Fz ρ σ) (hD : Valid m D)
    (h14 : ∀ l < m, σ.nat (arrAddr 14 l) = D l) (h307 : σ.nat 307 = bcode 4 m D)
    (h308 : σ.nat 308 = vsum m D) :
    Sp (ctxOf G w) inc σ (fun σ' => ∃ D', Valid m D' ∧ (∀ l < m, σ'.nat (arrAddr 14 l) = D' l) ∧
      σ'.nat 307 = bcode 4 m D' ∧ σ'.nat 308 = vsum m D' ∧
      bcode 3 m D' = (bcode 3 m D + 1) % 3 ^ m ∧
      (∀ a, Out a → (∀ i, a ≠ arrAddr 14 i) → σ'.nat a = σ.nat a) ∧
      σ'.nat 306 = σ.nat 306 ∧ σ'.nat 309 = σ.nat 309 ∧
      σ'.clk ≤ σ.clk + 5 + 11 * (2 * (m + 1) + 1)) := by
  unfold inc
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp [ctxOf]; exact one_le_Mb n) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp [ctxOf]; exact le_Mb (small_le_Bd (by omega))) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_loop (IncInv (m := m) σ D) (fun τ => 2 * (m + 1 - τ.nat 350) + τ.nat 351) (by simp [Cond.wf]) ?_
    (fun τ hI hc => incBody_step G w ρ σ D hF hD τ hI hc) ?_
  · refine ⟨D, hD, ?_, by simp [h307], by simp [h308], by simp, by simp, by simp, by simp, ?_,
      by intro h; simp at h, ?_, by simp, by simp, by simp⟩
    · intro l hl; simp [arrAddr_ne_small', h14 l hl]
    · intro _; simp
    · intro a ha hna
      simp [Out_ne ha (x := 350) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 351) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 353) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 354) (by norm_num) (by norm_num) (by norm_num)]
  · rintro τ ⟨D', hD', h14', h307', h308', h350, h353, h354, h351, hgo1, hgo0, hout, h306, h309, hclk⟩ hc
    simp only [Cond.eval, h354, not_lt, Nat.le_zero] at hc
    refine ⟨D', hD', fun l hl => by simpa using h14' l hl, by simpa using h307', by simpa using h308',
      hgo0 hc, fun a ha hna => by simpa using hout a ha hna, by simpa using h306, by simpa using h309, ?_⟩
    simp only [tick_clk]; omega
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
theorem passIf_spec (τ : HState) (t j : ℕ) (D : ℕ → ℕ) (hF : Fz ρ τ)
    (hT : TabP G w ρ τ (fun V => vsum m V < t ∨ (vsum m V = t ∧ bcode 3 m V < j)))
    (hD : Valid m D) (h3 : bcode 3 m D = j) (ht1 : 1 ≤ t) (htk : t ≤ k)
    (h14 : ∀ l < m, τ.nat (arrAddr 14 l) = D l) (h307 : τ.nat 307 = bcode 4 m D)
    (h308 : τ.nat 308 = vsum m D) (h306 : τ.nat 306 = t) :
    Sp (ctxOf G w) (ite (.nle 308 306) (ite (.nle 306 308) process skip) skip) τ (fun τ' =>
      Fz ρ τ' ∧ TabP G w ρ τ' (fun V => vsum m V < t ∨ (vsum m V = t ∧ bcode 3 m V < j + 1)) ∧
      (∀ l < m, τ'.nat (arrAddr 14 l) = D l) ∧ τ'.nat 307 = τ.nat 307 ∧ τ'.nat 308 = τ.nat 308 ∧
      τ'.nat 309 = τ.nat 309 ∧ τ'.nat 306 = τ.nat 306 ∧
      τ'.clk ≤ τ.clk + 8 + (60 + 26 * t) * m) := by
  have skipcase : vsum m D ≠ t → ∀ τ' : HState, τ'.nat = τ.nat → τ'.clk ≤ τ.clk + 2 →
      Fz ρ τ' ∧ TabP G w ρ τ' (fun V => vsum m V < t ∨ (vsum m V = t ∧ bcode 3 m V < j + 1)) ∧
      (∀ l < m, τ'.nat (arrAddr 14 l) = D l) ∧ τ'.nat 307 = τ.nat 307 ∧ τ'.nat 308 = τ.nat 308 ∧
      τ'.nat 309 = τ.nat 309 ∧ τ'.nat 306 = τ.nat 306 ∧
      τ'.clk ≤ τ.clk + 8 + (60 + 26 * t) * m := by
    intro hne τ' hnat hclk
    refine ⟨Fz_out ρ hF (fun a _ => by rw [hnat]), ?_, fun l hl => by rw [hnat, h14 l hl],
      by rw [hnat], by rw [hnat], by rw [hnat], by rw [hnat], by omega⟩
    intro V hV h1 hS
    have := hT V hV h1 ?_
    · simpa [hnat] using this
    rcases hS with hS | ⟨hS, hS'⟩
    · exact Or.inl hS
    · refine Or.inr ⟨hS, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hS' with h | h
      · exact h
      · exfalso; rw [← h3] at h
        have := valid_eq_of_bcode (le_refl 3) hV hD h
        subst this; exact hne hS
  refine sp_ite (by simp [Cond.wf]) (fun h1 => ?_) (fun h1 => ?_)
  · refine sp_ite (by simp [Cond.wf]) (fun h2 => ?_) (fun h2 => ?_)
    · simp only [Cond.eval, tick_nat, h308, h306] at h1 h2
      have hs : vsum m D = t := le_antisymm h1 h2
      have hF' : Fz ρ τ.tick.tick := Fz_out ρ hF (fun a _ => rfl)
      refine Sp.mono (process_spec G w ρ τ.tick.tick t D hF' ?_ hD hs ht1 htk (by simpa using h306)
        (by simpa using h307) (fun l hl => by simpa using h14 l hl)) ?_
      · refine TabP_mono G w ρ (TabP_out G w ρ hT (fun a _ => rfl)) ?_
        intro V hV; left; omega
      rintro τ' ⟨p10, pout, p306, p307, p308, p309, pclk⟩
      have pfix : ∀ a, FixC a → τ'.nat a = τ.nat a := fun a ha =>
        (pout a (Out_of_FixC ha) (by
          rcases ha with ha | ha | ⟨A, i, hA, rfl⟩
          · unfold arrAddr; omega
          · unfold arrAddr; omega
          · intro e; have := ((arrAddr_inj (by omega) (by norm_num)).1 e).1; omega)).trans rfl
      refine ⟨Fz_congr ρ hF pfix, ?_, ?_, by simpa using p307, by simpa using p308,
        by simpa using p309, by simpa using p306, by simp at pclk; omega⟩
      · intro V hV hv1 hS
        by_cases hVD : V = D
        · subst hVD; simpa [hs] using p10
        · have hne : bcode 4 m V ≠ bcode 4 m D := fun e => hVD (valid_eq_of_bcode (by norm_num) hV hD e)
          have e10 : τ'.arr 10 (bcode 4 m V) = τ.arr 10 (bcode 4 m V) := by
            simp only [arr_def]
            exact pout _ (Out_arr _ _) (by
              intro e; exact hne ((arrAddr_inj (by norm_num) (by norm_num)).1 e).2)
          rw [e10]
          apply hT V hV hv1
          rcases hS with hS | ⟨hS, hS'⟩
          · exact Or.inl hS
          · refine Or.inr ⟨hS, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hS' with h | h
            · exact h
            · exfalso; rw [← h3] at h; exact hVD (valid_eq_of_bcode (le_refl 3) hV hD h)
      · intro l hl
        rw [pout _ (Out_arr _ _) (by
          intro e; have := ((arrAddr_inj (by norm_num) (by norm_num)).1 e).1; omega)]
        simpa using h14 l hl
    · simp only [Cond.eval, tick_nat, h308, h306, not_le] at h1 h2
      exact sp_skip (skipcase (by omega) _ rfl (by simp))
  · simp only [Cond.eval, h308, h306, not_le] at h1
    exact sp_skip (skipcase (by omega) _ rfl (by simp))
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
theorem pow3_le_Bd {n m k : ℕ} (hn : n = m + k) : 3 ^ m ≤ Bd n :=
  le_trans (Nat.pow_le_pow_left (by norm_num) m) (pow4_le_Bd (by rw [hn]; nlinarith))
theorem pow4m_le_Bd {n m k : ℕ} (hn : n = m + k) : 4 ^ m ≤ Bd n :=
  pow4_le_Bd (by rw [hn]; nlinarith)
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
def PB (m t : ℕ) : ℕ := 50 + (82 + 26 * t) * m
def PassInv (c0 t : ℕ) (τ : HState) : Prop :=
  ∃ D, Valid m D ∧ (∀ l < m, τ.nat (arrAddr 14 l) = D l) ∧ τ.nat 307 = bcode 4 m D ∧
    τ.nat 308 = vsum m D ∧ τ.nat 309 ≤ 3 ^ m ∧ bcode 3 m D = τ.nat 309 % 3 ^ m ∧ τ.nat 306 = t ∧
    Fz ρ τ ∧ TabP G w ρ τ (fun V => vsum m V < t ∨ (vsum m V = t ∧ bcode 3 m V < τ.nat 309)) ∧
    τ.clk + PB m t * (3 ^ m - τ.nat 309) ≤ c0 + PB m t * 3 ^ m
theorem passBody_step (c0 t : ℕ) (ht1 : 1 ≤ t) (htk : t ≤ k) (τ : HState)
    (hI : PassInv G w ρ c0 t τ) (hc : (Cond.nlt 309 304).eval τ) :
    Sp (ctxOf G w) passBody τ.tick (fun τ' => PassInv G w ρ c0 t τ' ∧
      3 ^ m - τ'.nat 309 < 3 ^ m - τ.nat 309) := by
  obtain ⟨D, hD, h14, h307, h308, h309, h3, h306, hF, hT, hclk⟩ := hI
  have hF' := hF
  obtain ⟨-, -, -, h304⟩ := hF'
  simp only [Cond.eval, h304] at hc
  obtain ⟨j, hj⟩ : ∃ j, τ.nat 309 = j := ⟨_, rfl⟩
  rw [hj] at h309 h3 hclk hT hc
  rw [Nat.mod_eq_of_lt hc] at h3
  have hM : (ctxOf G w).M = Mb n := rfl
  have hn := n_eq ρ
  unfold passBody
  refine sp_seq (Sp.mono (passIf_spec G w ρ τ.tick t j D (Fz_out ρ hF (fun a _ => rfl))
    (TabP_out G w ρ hT (fun a _ => rfl)) hD h3 ht1 htk (fun l hl => by simpa using h14 l hl)
    (by simpa using h307) (by simpa using h308) (by simpa using h306)) ?_)
  rintro τq ⟨qF, qT, q14, q307, q308, q309, q306, qclk⟩
  refine sp_seq (Sp.mono (inc_spec G w ρ τq D qF hD q14 (by rw [q307]; simpa using h307)
    (by rw [q308]; simpa using h308)) ?_)
  rintro τi ⟨D', hD', i14, i307, i308, i3, iout, i306, i309, iclk⟩
  have ifix : ∀ a, FixC a → τi.nat a = τq.nat a := fun a ha => iout a (Out_of_FixC ha) (by
    rcases ha with ha | ha | ⟨A, i, hA, rfl⟩
    · intro i; unfold arrAddr; omega
    · intro i; unfold arrAddr; omega
    · intro i e; have := ((arrAddr_inj (by omega) (by norm_num)).1 e).1; omega)
  have i10 : ∀ i, τi.arr 10 i = τq.arr 10 i := fun i => iout _ (Out_arr _ _) (by
    intro i' e; have := ((arrAddr_inj (by norm_num) (by norm_num)).1 e).1; omega)
  have i309' : τi.nat 309 = j := by rw [i309, q309]; simpa using hj
  refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
  · rw [i309', hM]
    have h3m : 3 ^ m ≤ Bd n := pow3_le_Bd hn
    exact le_Mb (by omega)
  refine ⟨⟨D', hD', fun l hl => by simpa [arrAddr_ne_small'] using i14 l hl, by simpa using i307, by simpa using i308,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [i309']; omega
  · simp [i309', i3, h3]
  · simp [i306, q306, h306]
  · exact Fz_out ρ (Fz_congr ρ qF ifix) (fun a _ => by simp [Out_ne ‹Out a› (x := 309) (by norm_num) (by norm_num) (by norm_num)])
  · have := TabP_congr G w ρ qT i10
    intro V hV h1 hS
    have e : (τi.setN 309 (τi.nat 309 + 1)).tick.arr 10 (bcode 4 m V) = τi.arr 10 (bcode 4 m V) := by
      simp [arrAddr_ne_small']
    rw [e]; apply this V hV h1
    simpa [i309'] using hS
  · simp only [tick_clk, setN_clk, tick_nat, setN_nat, if_true, i309']
    simp only [tick_clk] at qclk
    have : 3 ^ m - (j + 1) + 1 = 3 ^ m - j := by omega
    have h2 : PB m t * (3 ^ m - j) = PB m t * (3 ^ m - (j + 1)) + PB m t := by
      rw [← this, mul_add, mul_one]
    have hPB : PB m t = 50 + (82 + 26 * t) * m := rfl
    have : (82 + 26 * t) * m = (60 + 26 * t) * m + 22 * m := by ring
    omega
  · simp [i309']; omega
def RInv (τ0 τ : HState) : Prop :=
  τ.nat 360 ≤ m ∧ (∀ l < τ.nat 360, τ.nat (arrAddr 14 l) = 0) ∧ τ.nat 369 = 0 ∧
    (∀ a, Out a → (∀ i, a ≠ arrAddr 14 i) → τ.nat a = τ0.nat a) ∧ τ.nat 306 = τ0.nat 306 ∧
    τ.clk + 3 * (m - τ.nat 360) ≤ τ0.clk + 2 + 3 * m
theorem layer_spec (τ : HState) (t : ℕ) (hF : Fz ρ τ) (h306 : τ.nat 306 = t) (ht1 : 1 ≤ t)
    (htk : t ≤ k) (hT : TabP G w ρ τ (fun V => vsum m V < t)) :
    Sp (ctxOf G w) layerBody τ (fun τ' => Fz ρ τ' ∧ τ'.nat 306 = t + 1 ∧
      TabP G w ρ τ' (fun V => vsum m V < t + 1) ∧ τ'.clk ≤ τ.clk + 9 + 3 * m + PB m t * 3 ^ m) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hn := n_eq ρ
  have hsq := le_sq4 n
  have hF' := hF
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, -, -, h304⟩ := hF'
  unfold layerBody
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_loop (RInv (m := m) τ) (fun τ' => m - τ'.nat 360) (by simp [Cond.wf]) ?_ ?_ ?_)
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp⟩
    intro a ha _
    simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 369) (by norm_num) (by norm_num) (by norm_num)]
  · rintro τ1 ⟨r360, r14, r369, rout, r306, rclk⟩ hc
    have t2 : τ1.nat 2 = m := by rw [rout 2 (by left; norm_num) (fun i => by unfold arrAddr; omega), b2]
    simp only [Cond.eval, t2] at hc
    refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · simp [arrAddr_ne_small', small_ne_arrAddr]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [arrAddr_ne_small', small_ne_arrAddr]; omega
    · intro l hl
      simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr] at hl ⊢
      split_ifs with hli
      · exact r369
      · exact r14 l (by omega)
    · simp [arrAddr_ne_small', small_ne_arrAddr, r369]
    · intro a ha hna
      simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num), not_arr14 hna,
        rout a ha hna]
    · simp [arrAddr_ne_small', small_ne_arrAddr, r306]
    · simp [arrAddr_ne_small', small_ne_arrAddr]; omega
    · simp [arrAddr_ne_small', small_ne_arrAddr]; omega
  rintro τr ⟨r360, r14, r369, rout, r306, rclk⟩ hc
  have t2 : τr.nat 2 = m := by rw [rout 2 (by left; norm_num) (fun i => by unfold arrAddr; omega), b2]
  simp only [Cond.eval, t2, not_lt] at hc
  have hr360 : τr.nat 360 = m := by omega
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_gen (fun τs => (∀ l < m, τs.nat (arrAddr 14 l) = 0) ∧ τs.nat 307 = 0 ∧ τs.nat 308 = 0 ∧
    τs.nat 309 = 0 ∧ τs.nat 306 = t ∧ τs.clk ≤ τ.clk + 6 + 3 * m ∧
    (∀ a, Out a → (∀ i, a ≠ arrAddr 14 i) → τs.nat a = τ.nat a)) ?_ ?_
  · refine ⟨fun l hl => ?_, by simp, by simp, by simp, by simp [r306, h306], ?_, ?_⟩
    · simp [arrAddr_ne_small', small_ne_arrAddr]; exact r14 l (by omega)
    · simp [hr360] at rclk ⊢; omega
    · intro a ha hna
      simp [Out_ne ha (x := 307) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 308) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 309) (by norm_num) (by norm_num) (by norm_num), rout a ha hna]
  rintro τs ⟨s14, s307, s308, s309, s306, sclk, sout⟩
  have sfix : ∀ a, FixC a → τs.nat a = τ.nat a := fun a ha => sout a (Out_of_FixC ha) (by
    rcases ha with ha | ha | ⟨A, i, hA, rfl⟩
    · intro i; unfold arrAddr; omega
    · intro i; unfold arrAddr; omega
    · intro i e; have := ((arrAddr_inj (by omega) (by norm_num)).1 e).1; omega)
  have s10 : ∀ i, τs.arr 10 i = τ.arr 10 i := fun i => sout _ (Out_arr _ _) (by
    intro i' e; have := ((arrAddr_inj (by norm_num) (by norm_num)).1 e).1; omega)
  refine sp_seq (sp_loop (PassInv G w ρ τs.clk t) (fun τ' => 3 ^ m - τ'.nat 309) (by simp [Cond.wf]) ?_
    (fun τ' hI hc => passBody_step G w ρ τs.clk t ht1 htk τ' hI hc) ?_)
  · refine ⟨fun _ => 0, fun l => by simp, s14, by simp [s307, bcode], by simp [s308, vsum], by simp [s309],
      by simp [s309, bcode], s306, Fz_congr ρ hF sfix, ?_, by simp [s309]⟩
    refine TabP_mono G w ρ (TabP_congr G w ρ hT s10) ?_
    intro V hV; rcases hV with h | ⟨-, h⟩
    · exact h
    · simp [s309] at h
  rintro τp ⟨D, hD, p14, p307, p308, p309, p3, p306, pF, pT, pclk⟩ hc
  have pF' := pF
  obtain ⟨-, -, -, p304⟩ := pF'
  simp only [Cond.eval, p304, not_lt] at hc
  have hp : τp.nat 309 = 3 ^ m := by omega
  refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
  · simp [p306]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
  refine ⟨Fz_out ρ pF (fun a ha => by
      simp [Out_ne ha (x := 306) (by norm_num) (by norm_num) (by norm_num)]), by simp [p306], ?_, ?_⟩
  · intro V hV h1 hS
    have e : (τp.tick.setN 306 (τp.tick.nat 306 + 1)).tick.arr 10 (bcode 4 m V) =
        τp.arr 10 (bcode 4 m V) := by simp [arrAddr_ne_small', small_ne_arrAddr]
    rw [e]; apply pT V hV h1
    rw [hp]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hS with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, bcode3_lt hV⟩
  · simp [hp] at pclk ⊢; omega
def LB (m k : ℕ) : ℕ := 10 + 3 * m + PB m k * 3 ^ m
theorem dp_spec (σ : HState) (hF : Fz ρ σ) (hk1 : 1 ≤ k) :
    Sp (ctxOf G w) dp σ (fun σ' => Fz ρ σ' ∧ TabP G w ρ σ' (fun V => vsum m V ≤ k) ∧
      σ'.clk ≤ σ.clk + 2 + LB m k * k) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hn := n_eq ρ
  have hsq := le_sq4 n
  have hF' := hF
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, -, -, h304⟩ := hF'
  unfold dp
  refine sp_seq (sp_nconst (by norm_num) (by rw [hM]; exact one_le_Mb n) ?_)
  refine sp_loop (fun τ => Fz ρ τ ∧ 1 ≤ τ.nat 306 ∧ τ.nat 306 ≤ k + 1 ∧
      TabP G w ρ τ (fun V => vsum m V < τ.nat 306) ∧
      τ.clk + LB m k * (k + 1 - τ.nat 306) ≤ σ.clk + 1 + LB m k * k)
    (fun τ => k + 1 - τ.nat 306) (by simp [Cond.wf]) ?_ ?_ ?_
  · refine ⟨Fz_out ρ hF (fun a ha => by
      simp [Out_ne ha (x := 306) (by norm_num) (by norm_num) (by norm_num)]), by simp, by simp <;> omega,
      ?_, by simp⟩
    intro V _ h1 h2; simp at h2; omega
  · rintro τ ⟨iF, i1, ik, iT, iclk⟩ hc
    have iF' := iF
    obtain ⟨⟨-, c1, -, -, -⟩, -, -, -⟩ := iF'
    simp only [Cond.eval, c1] at hc
    obtain ⟨t, ht⟩ : ∃ t, τ.nat 306 = t := ⟨_, rfl⟩
    rw [ht] at i1 ik iT iclk hc
    refine Sp.mono (layer_spec G w ρ τ.tick t (Fz_out ρ iF (fun a _ => rfl)) (by simpa using ht) i1 hc
      (TabP_out G w ρ iT (fun a _ => rfl))) ?_
    rintro τ' ⟨lF, l306, lT, lclk⟩
    refine ⟨⟨lF, by omega, by omega, by rw [l306]; exact lT, ?_⟩, by omega⟩
    rw [l306]
    have hPB : PB m t ≤ PB m k := by
      unfold PB; have := Nat.mul_le_mul_right m (show 82 + 26 * t ≤ 82 + 26 * k by omega); omega
    have hPB3 := Nat.mul_le_mul_right (3 ^ m) hPB
    have : k + 1 - t = (k + 1 - (t + 1)) + 1 := by omega
    rw [this, mul_add, mul_one] at iclk
    simp only [tick_clk] at lclk
    unfold LB at iclk ⊢
    omega
  · rintro τ ⟨iF, i1, ik, iT, iclk⟩ hc
    have iF' := iF
    obtain ⟨⟨-, c1, -, -, -⟩, -, -, -⟩ := iF'
    simp only [Cond.eval, c1, not_le] at hc
    have h6 : τ.nat 306 = k + 1 := by omega
    refine ⟨Fz_out ρ iF (fun a _ => rfl), ?_, ?_⟩
    · intro V hV h1 hS
      exact iT V hV h1 (by rw [h6]; omega)
    · simp only [tick_clk]; rw [h6] at iclk; simp at iclk; omega
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
theorem not_arrA {a A : ℕ} (h : ∀ i, a ≠ arrAddr A i) (i : ℕ) : (a = arrAddr A i) = False := by
  simp [h i]
theorem pow2_le_Bd' {n e : ℕ} (h : e ≤ n * n) : 2 ^ e ≤ Bd n :=
  le_trans (Nat.pow_le_pow_right (by norm_num) h) (pow_nn_le_Bd n)
theorem row_bound {n m k i : ℕ} (hn : n = m + k) (hi : i ≤ m) :
    i * (m + k) + (m + k) ≤ n * n + 4 * n + 4 := by
  subst hn; have := Nat.mul_le_mul_right (m + k) hi; nlinarith
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
theorem initP4_spec (hn : n = m + k) (σ : HState) (h2 : σ.nat 2 = m) :
    Sp (ctxOf G w) initP4 σ (fun σ' => P4ok (m := m) σ' ∧
      (∀ a, Out a → (∀ i, a ≠ arrAddr 11 i) → σ'.nat a = σ.nat a) ∧ σ'.clk ≤ σ.clk + 3 + 5 * m) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have h4m := pow4m_le_Bd hn
  unfold initP4
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by rw [hM]; exact one_le_Mb n) ?_)
  refine sp_loop (fun τ => τ.nat 360 ≤ m ∧ τ.nat 361 = 4 ^ τ.nat 360 ∧
      (∀ l < τ.nat 360, τ.nat (arrAddr 11 l) = 4 ^ l) ∧
      (∀ a, Out a → (∀ i, a ≠ arrAddr 11 i) → τ.nat a = σ.nat a) ∧
      τ.clk + 5 * (m - τ.nat 360) ≤ σ.clk + 2 + 5 * m)
    (fun τ => m - τ.nat 360) (by simp [Cond.wf]) ?_ ?_ ?_
  · refine ⟨by simp, by simp, by simp, ?_, by simp⟩
    intro a ha _
    simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 361) (by norm_num) (by norm_num) (by norm_num)]
  · rintro τ ⟨i360, i361, i11, iout, iclk⟩ hc
    have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (fun i => by unfold arrAddr; omega), h2]
    simp only [Cond.eval, t2] at hc
    obtain ⟨i, hi⟩ : ∃ i, τ.nat 360 = i := ⟨_, rfl⟩
    rw [hi] at i360 i361 i11 iclk hc
    have hp : 4 ^ i * 4 ≤ 4 ^ m := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hc
    refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · simp [arrAddr_ne_small', small_ne_arrAddr, i361]; rw [hM]; exact le_Mb (by omega)
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · simp [arrAddr_ne_small', small_ne_arrAddr, i361]; rw [hM]; exact le_Mb (by omega)
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; rw [hM]
      exact le_Mb (le_trans (by have := lt_pow4 m; omega) h4m)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; omega
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi, i361, pow_succ]; ring
    · intro l hl
      simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, hi] at hl ⊢
      split_ifs with h
      · rw [h, i361]
      · exact i11 l (by omega)
    · intro a ha hna
      simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 361) (by norm_num) (by norm_num) (by norm_num), not_arrA hna, iout a ha hna]
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; omega
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; omega
  · rintro τ ⟨i360, i361, i11, iout, iclk⟩ hc
    have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (fun i => by unfold arrAddr; omega), h2]
    simp only [Cond.eval, t2, not_lt] at hc
    refine ⟨fun l hl => by simpa using i11 l (by omega), fun a ha hna => by simpa using iout a ha hna, ?_⟩
    simp only [tick_clk]; omega
theorem initRow_spec (hn : n = m + k) (σ : HState) (h1 : σ.nat 1 = k) (h2 : σ.nat 2 = m) :
    Sp (ctxOf G w) initRow σ (fun σ' => (∀ l ≤ m, σ'.nat (arrAddr 13 (2 * l)) = l * (m + k)) ∧
      (∀ a, Out a → (∀ i, a ≠ arrAddr 13 i) → σ'.nat a = σ.nat a) ∧
      σ'.clk ≤ σ.clk + 4 + 6 * (m + 1)) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hsq := le_sq4 n
  unfold initRow
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp [h1, h2]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
  refine sp_loop (fun τ => τ.nat 360 ≤ m + 1 ∧ τ.nat 362 = τ.nat 360 * (m + k) ∧ τ.nat 363 = m + k ∧
      (∀ l < τ.nat 360, τ.nat (arrAddr 13 (2 * l)) = l * (m + k)) ∧
      (∀ a, Out a → (∀ i, a ≠ arrAddr 13 i) → τ.nat a = σ.nat a) ∧
      τ.clk + 6 * (m + 1 - τ.nat 360) ≤ σ.clk + 3 + 6 * (m + 1))
    (fun τ => m + 1 - τ.nat 360) (by simp [Cond.wf]) ?_ ?_ ?_
  · refine ⟨by simp, by simp, by simp [h1, h2], by simp, ?_, by simp⟩
    intro a ha _
    simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 362) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 363) (by norm_num) (by norm_num) (by norm_num)]
  · rintro τ ⟨i360, i362, i363, i13, iout, iclk⟩ hc
    have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (fun i => by unfold arrAddr; omega), h2]
    simp only [Cond.eval, t2] at hc
    obtain ⟨i, hi⟩ : ∃ i, τ.nat 360 = i := ⟨_, rfl⟩
    rw [hi] at i360 i362 i13 iclk hc
    have hb := row_bound hn (i := i) (by omega)
    refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · simp [hi]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
    refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · simp [arrAddr_ne_small', small_ne_arrAddr, i362, i363]; rw [hM]
      exact le_Mb (small_le_Bd hb)
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; omega
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi, i362, i363]; ring
    · simp [arrAddr_ne_small', small_ne_arrAddr, i363]
    · intro l hl
      simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, hi] at hl ⊢
      split_ifs with h
      · rw [i362, show l = i by omega]
      · exact i13 l (by omega)
    · intro a ha hna
      simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 362) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 364) (by norm_num) (by norm_num) (by norm_num), not_arrA hna, iout a ha hna]
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; omega
    · simp [arrAddr_ne_small', small_ne_arrAddr, hi]; omega
  · rintro τ ⟨i360, i362, i363, i13, iout, iclk⟩ hc
    have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (fun i => by unfold arrAddr; omega), h2]
    simp only [Cond.eval, t2, not_le] at hc
    refine ⟨fun l hl => by simpa using i13 l (by omega), fun a ha hna => by simpa using iout a ha hna, ?_⟩
    simp only [tick_clk]; omega
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
theorem ln_bound {n v q : ℕ} (hv : v < n) (hq : q < n) : q * v + v ≤ n * n + 4 * n + 4 := by
  have : (q + 1) * v ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  nlinarith
theorem E_bound {n m k : ℕ} (hn : n = m + k) : m * (m + k) ≤ n * n := by
  subst hn; exact Nat.mul_le_mul_right _ (by omega)
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
def LNInv (σ : HState) (τ : HState) : Prop :=
  τ.nat 360 ≤ m ∧ (∀ l : Fin m, (l : ℕ) < τ.nat 360 → τ.nat (arrAddr 13 (2 * l + 1)) = (ρ (.inl l) : ℕ) * n) ∧
    (∀ a, Out a → (∀ l, a ≠ arrAddr 13 (2 * l + 1)) → τ.nat a = σ.nat a) ∧
    τ.clk + (3 * n + 10) * (m - τ.nat 360) ≤ σ.clk + 1 + (3 * n + 10) * m
theorem lnBody_step (σ : HState) (hB : Base ρ σ) (τ : HState) (hI : LNInv ρ σ τ)
    (hc : (Cond.nlt 360 2).eval τ) :
    Sp (ctxOf G w) lnBody τ.tick (fun τ' => LNInv ρ σ τ' ∧ m - τ'.nat 360 < m - τ.nat 360) := by
  obtain ⟨i360, i13, iout, iclk⟩ := hI
  obtain ⟨b0, b1, b2, bR, bL⟩ := hB
  have hM : (ctxOf G w).M = Mb n := rfl
  have hn := n_eq ρ
  have hsq := le_sq4 n
  have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (fun l => by unfold arrAddr; omega), b2]
  have t0 : τ.nat 0 = n := by rw [iout 0 (by left; norm_num) (fun l => by unfold arrAddr; omega), b0]
  simp only [Cond.eval, t2] at hc
  obtain ⟨i, hi⟩ : ∃ i, τ.nat 360 = i := ⟨_, rfl⟩
  rw [hi] at i360 i13 iclk hc
  set v := (ρ (.inl ⟨i, hc⟩) : ℕ) with hv
  have hvn : v < n := (ρ (.inl ⟨i, hc⟩)).isLt
  have t3 : τ.nat (arrAddr 3 i) = v := by
    rw [iout _ (Out_arr _ _) (fun l e => by
      have := ((arrAddr_inj (by norm_num) (by norm_num)).1 e).1; omega)]
    have := bL ⟨i, hc⟩; simpa using this
  unfold lnBody
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_gen (fun τ1 => τ1.nat 365 = v ∧ τ1.nat 366 = 0 ∧ τ1.nat 367 = 0 ∧ τ1.clk = τ.clk + 4 ∧
    ∀ a, a ≠ 365 → a ≠ 366 → a ≠ 367 → τ1.nat a = τ.nat a) ?_ ?_
  · refine ⟨by simp [hi, t3], by simp, by simp, by simp, fun a h1 h2 h3 => by simp [h1, h2, h3]⟩
  rintro τ1 ⟨e365, e366, e367, eclk, eo⟩
  have e0 : τ1.nat 0 = n := by rw [eo 0 (by norm_num) (by norm_num) (by norm_num), t0]
  refine sp_seq (sp_loop (fun τ2 => τ2.nat 367 ≤ n ∧ τ2.nat 366 = τ2.nat 367 * v ∧ τ2.nat 365 = v ∧
      (∀ a, a ≠ 366 → a ≠ 367 → τ2.nat a = τ1.nat a) ∧ τ2.clk + 3 * (n - τ2.nat 367) ≤ τ1.clk + 3 * n)
    (fun τ2 => n - τ2.nat 367) (by simp [Cond.wf]) ⟨by omega, by simp [e366, e367], e365,
      fun _ _ _ => rfl, by simp [e367]⟩ ?_ ?_)
  · rintro τ2 ⟨j367, j366, j365, jo, jclk⟩ hc2
    have j0 : τ2.nat 0 = n := by rw [jo 0 (by norm_num) (by norm_num), e0]
    simp only [Cond.eval, j0] at hc2
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · rw [hM]; simp only [tick_nat]; rw [j366, j365]; exact le_Mb (small_le_Bd (ln_bound hvn hc2))
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · simp; rw [hM]; exact le_Mb (small_le_Bd (by omega))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp; omega
    · simp [j366, j365]; ring
    · simp [j365]
    · intro a h1 h2; simp [h1, h2, jo a h1 h2]
    · simp; omega
    · simp; omega
  rintro τ2 ⟨j367, j366, j365, jo, jclk⟩ hc2
  have j0 : τ2.nat 0 = n := by rw [jo 0 (by norm_num) (by norm_num), e0]
  simp only [Cond.eval, j0, not_lt] at hc2
  have hq : τ2.nat 367 = n := by omega
  have j360 : τ2.nat 360 = i := by
    rw [jo 360 (by norm_num) (by norm_num), eo 360 (by norm_num) (by norm_num) (by norm_num), hi]
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp [j360]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
  refine sp_seq (sp_naddi (by norm_num) (by norm_num) ?_ ?_)
  · simp [j360]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
  refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
  · simp [arrAddr_ne_small', small_ne_arrAddr, j360]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
  have hfr : ∀ a, a ≠ 365 → a ≠ 366 → a ≠ 367 → τ2.nat a = τ.nat a := fun a h1 h2 h3 => by
    rw [jo a h2 h3, eo a h1 h2 h3]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [arrAddr_ne_small', small_ne_arrAddr, j360]; omega
  · intro l hl
    simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, j360] at hl ⊢
    split_ifs with h
    · have hli : (l : ℕ) = i := by omega
      have : l = ⟨i, hc⟩ := Fin.ext hli
      rw [j366, hq, this, ← hv, mul_comm]
    · rw [hfr _ (by unfold arrAddr; omega) (by unfold arrAddr; omega) (by unfold arrAddr; omega)]
      exact i13 l (by omega)
  · intro a ha hna
    have hna' := hna i; rw [two_mul] at hna'
    simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 364) (by norm_num) (by norm_num) (by norm_num), hna', j360,
      jo a (Out_ne ha (by norm_num) (by norm_num) (by norm_num)) (Out_ne ha (by norm_num) (by norm_num) (by norm_num)),
      eo a (Out_ne ha (by norm_num) (by norm_num) (by norm_num)) (Out_ne ha (by norm_num) (by norm_num) (by norm_num))
        (Out_ne ha (by norm_num) (by norm_num) (by norm_num)), iout a ha hna]
  · simp [arrAddr_ne_small', small_ne_arrAddr, j360]
    rw [hq] at jclk; simp at jclk
    have : m - (i + 1) + 1 = m - i := by omega
    have h2 : (3 * n + 10) * (m - i) = (3 * n + 10) * (m - (i + 1)) + (3 * n + 10) := by
      rw [← this, mul_add, mul_one]
    omega
  · simp [arrAddr_ne_small', small_ne_arrAddr, j360]; omega
theorem initLN_spec (σ : HState) (hB : Base ρ σ) :
    Sp (ctxOf G w) initLN σ (fun σ' =>
      (∀ l : Fin m, σ'.nat (arrAddr 13 (2 * l + 1)) = (ρ (.inl l) : ℕ) * n) ∧
      (∀ a, Out a → (∀ l, a ≠ arrAddr 13 (2 * l + 1)) → σ'.nat a = σ.nat a) ∧
      σ'.clk ≤ σ.clk + 2 + (3 * n + 10) * m) := by
  have hB' := hB
  obtain ⟨b0, b1, b2, bR, bL⟩ := hB'
  unfold initLN
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_loop (LNInv ρ σ) (fun τ => m - τ.nat 360) (by simp [Cond.wf]) ?_
    (fun τ hI hc => lnBody_step G w ρ σ hB τ hI hc) ?_
  · refine ⟨by simp, fun l hl => by simp at hl, ?_, by simp⟩
    intro a ha _
    simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num)]
  · rintro τ ⟨i360, i13, iout, iclk⟩ hc
    have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (fun l => by unfold arrAddr; omega), b2]
    simp only [Cond.eval, t2, not_lt] at hc
    have h360 : τ.nat 360 = m := by omega
    refine ⟨fun l => by simpa using i13 l (by omega), fun a ha hna => by simpa using iout a ha hna, ?_⟩
    rw [h360] at iclk; simp at iclk; simp only [tick_clk]; omega
theorem initP2_spec (hn : n = m + k) (σ : HState) (h2 : σ.nat 2 = m) (h13 : σ.nat (arrAddr 13 (2 * m)) = m * (m + k)) :
    Sp (ctxOf G w) initP2 σ (fun σ' => (∀ e < m * (m + k), σ'.nat (arrAddr 12 e) = 2 ^ e) ∧
      (∀ a, Out a → (∀ i, a ≠ arrAddr 12 i) → σ'.nat a = σ.nat a) ∧
      σ'.clk ≤ σ.clk + 6 + 4 * (m * (m + k))) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hsq := le_sq4 n
  have hE := E_bound hn
  unfold initP2
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp [h2]; rw [hM]; exact le_Mb (small_le_Bd (by rw [hn]; omega))
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by rw [hM]; exact one_le_Mb n) ?_)
  refine sp_loop (fun τ => τ.nat 305 = m * (m + k) ∧ τ.nat 360 ≤ m * (m + k) ∧
      τ.nat 361 = 2 ^ τ.nat 360 ∧ (∀ e < τ.nat 360, τ.nat (arrAddr 12 e) = 2 ^ e) ∧
      (∀ a, Out a → (∀ i, a ≠ arrAddr 12 i) → τ.nat a = σ.nat a) ∧
      τ.clk + 4 * (m * (m + k) - τ.nat 360) ≤ σ.clk + 5 + 4 * (m * (m + k)))
    (fun τ => m * (m + k) - τ.nat 360) (by simp [Cond.wf]) ?_ ?_ ?_
  · refine ⟨?_, by simp, by simp, by simp, ?_, by simp⟩
    · simp [h2, arrAddr_ne_small', small_ne_arrAddr, ← two_mul, h13]
    · intro a ha _
      simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 361) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 305) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 364) (by norm_num) (by norm_num) (by norm_num)]
  · rintro τ ⟨i305, i360, i361, i12, iout, iclk⟩ hc
    simp only [Cond.eval, i305] at hc
    obtain ⟨e, he⟩ : ∃ e, τ.nat 360 = e := ⟨_, rfl⟩
    rw [he] at i360 i361 i12 iclk hc
    have hp : 2 ^ e * 2 ≤ Bd n := by
      rw [← pow_succ]; exact pow2_le_Bd' (by omega)
    refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · simp [arrAddr_ne_small', small_ne_arrAddr, i361]; rw [hM]; exact le_Mb (by omega)
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · simp [arrAddr_ne_small', small_ne_arrAddr, he]; rw [hM]; exact le_Mb (small_le_Bd (by omega))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [arrAddr_ne_small', small_ne_arrAddr, i305]
    · simp [arrAddr_ne_small', small_ne_arrAddr, he]; omega
    · simp [arrAddr_ne_small', small_ne_arrAddr, he, i361, pow_succ]; ring
    · intro l hl
      simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, he] at hl ⊢
      split_ifs with h
      · rw [h, i361]
      · exact i12 l (by omega)
    · intro a ha hna
      simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 361) (by norm_num) (by norm_num) (by norm_num), not_arrA hna, iout a ha hna]
    · simp [arrAddr_ne_small', small_ne_arrAddr, he]; omega
    · simp [arrAddr_ne_small', small_ne_arrAddr, he]; omega
  · rintro τ ⟨i305, i360, i361, i12, iout, iclk⟩ hc
    simp only [Cond.eval, i305, not_lt] at hc
    have h360 : τ.nat 360 = m * (m + k) := by omega
    refine ⟨fun e he => by simpa using i12 e (by omega), fun a ha hna => by simpa using iout a ha hna, ?_⟩
    rw [h360] at iclk; simp at iclk; simp only [tick_clk]; omega
theorem initP3_spec (hn : n = m + k) (σ : HState) (h2 : σ.nat 2 = m) :
    Sp (ctxOf G w) initP3 σ (fun σ' => σ'.nat 304 = 3 ^ m ∧
      (∀ a, Out a → a ≠ 304 → σ'.nat a = σ.nat a) ∧ σ'.clk ≤ σ.clk + 3 + 5 * m) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have h3m := pow3_le_Bd hn
  unfold initP3
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by rw [hM]; exact one_le_Mb n) ?_)
  refine sp_loop (fun τ => τ.nat 360 ≤ m ∧ τ.nat 304 = 3 ^ τ.nat 360 ∧
      (∀ a, Out a → a ≠ 304 → τ.nat a = σ.nat a) ∧
      τ.clk + 5 * (m - τ.nat 360) ≤ σ.clk + 2 + 5 * m)
    (fun τ => m - τ.nat 360) (by simp [Cond.wf]) ?_ ?_ ?_
  · refine ⟨by simp, by simp, ?_, by simp⟩
    intro a ha h304
    simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num), h304]
  · rintro τ ⟨i360, i304, iout, iclk⟩ hc
    have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (by norm_num), h2]
    simp only [Cond.eval, t2] at hc
    obtain ⟨i, hi⟩ : ∃ i, τ.nat 360 = i := ⟨_, rfl⟩
    rw [hi] at i360 i304 iclk hc
    have hp : 3 ^ i * 3 ≤ 3 ^ m := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hc
    refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · simp [i304]; rw [hM]; exact le_Mb (by omega)
    refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
    · simp [i304]; rw [hM]; exact le_Mb (by omega)
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · simp [hi]; rw [hM]; exact le_Mb (le_trans (by have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := m); omega) h3m)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [hi]; omega
    · simp [hi, i304, pow_succ]; ring
    · intro a ha h304
      simp [Out_ne ha (x := 360) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 368) (by norm_num) (by norm_num) (by norm_num), h304, iout a ha h304]
    · simp [hi]; omega
    · simp [hi]; omega
  · rintro τ ⟨i360, i304, iout, iclk⟩ hc
    have t2 : τ.nat 2 = m := by rw [iout 2 (by left; norm_num) (by norm_num), h2]
    simp only [Cond.eval, t2, not_lt] at hc
    have h360 : τ.nat 360 = m := by omega
    refine ⟨by simpa [h360] using i304, fun a ha h => by simpa using iout a ha h, ?_⟩
    rw [h360] at iclk; simp at iclk; simp only [tick_clk]; omega
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
theorem btP_wrN : ∀ x ∈ wrN btP, 400 ≤ x ∧ x < 450 := by decide
theorem btP_wrA : ∀ A ∈ wrA btP, A = 15 := by decide
theorem btP_noEmit : noEmit btP := by simp [btP, noEmit]
theorem btP_NW {a : ℕ} (h : ¬ Writes 400 450 [15] a) : NW btP a := by
  refine ⟨fun hm => h (Or.inl (btP_wrN a hm)), fun A hA i e => h (Or.inr ⟨15, by simp, ?_⟩)⟩
  rw [btP_wrA A hA] at e; exact ⟨i, e⟩
theorem tabCell_arr {A i : ℕ} (h1 : 10 ≤ A) (h2 : A < 15) : TabCell (arrAddr A i) :=
  Or.inr (Or.inr ⟨A, h1, h2, i, rfl⟩)
section inst
variable {n m k : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
  (ρ : Vertex m k ≃ Fin n)
theorem post3_of (σ : HState) (hT : TabP G w ρ σ (fun V => vsum m V ≤ k)) (hP4 : P4ok (m := m) σ)
    (h1 : σ.nat 1 = k) : Post3 (ctxOf G w) btP G w ρ σ := by
  intro d hd σ₁ hagree h400
  have hM : (ctxOf G w).M = Mb n := rfl
  have a10 : ∀ i, σ₁.nat (arrAddr 10 i) = σ.nat (arrAddr 10 i) := fun i =>
    hagree _ (tabCell_arr (by norm_num) (by norm_num))
  have a11 : ∀ i, σ₁.nat (arrAddr 11 i) = σ.nat (arrAddr 11 i) := fun i =>
    hagree _ (tabCell_arr (by norm_num) (by norm_num))
  have a1 : σ₁.nat 1 = k := by rw [hagree 1 (Or.inl (by norm_num)), h1]
  set cs := csN G w ρ
  have hd' := ext_valid hd
  have hds := ext_vsum hd
  have hsp : Sp (ctxOf G w) btP σ₁ (fun σ₂ => (∀ r : Fin k, σ₂.arr 15 r = Canon G w ρ d r) ∧
      σ₂.clk ≤ σ₁.clk + btCost n) := by
    unfold btP
    refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
    refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
    refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
    refine sp_loop (fun τ => ∃ V', Valid m V' ∧ vsum m V' = τ.nat 402 ∧ τ.nat 401 = bcode 4 m V' ∧
        τ.nat 402 ≤ k ∧ τ.nat 405 = 0 ∧
        (∀ r, τ.nat 402 ≤ r → r < k → τ.nat (arrAddr 15 r) = asgS m cs k (ext d) r) ∧
        (∀ r < τ.nat 402, asgS m cs k (ext d) r = asgS m cs (τ.nat 402) V' r) ∧
        (∀ i, τ.nat (arrAddr 10 i) = σ.nat (arrAddr 10 i) ∧ τ.nat (arrAddr 11 i) = σ.nat (arrAddr 11 i)) ∧
        τ.clk + 6 * τ.nat 402 ≤ σ₁.clk + 3 + 6 * k)
      (fun τ => τ.nat 402) (by simp [Cond.wf]) ?_ ?_ ?_
    · refine ⟨(ext d), hd', by simp [a1, hds], by simp [h400, loadCode_eq], by simp [a1], by simp,
        fun r h1' h2' => by simp [a1] at h1'; omega, fun r hr => by simp [a1], ?_, by simp [a1]⟩
      intro i; simp [arrAddr_ne_small', a10, a11]
    · rintro τ ⟨V', hV', hvs, h401, h402, h405, h15, hasg, htab, hclk⟩ hc
      simp only [Cond.eval, h405] at hc
      obtain ⟨r', hr'⟩ : ∃ r', τ.nat 402 = r' + 1 := ⟨τ.nat 402 - 1, by omega⟩
      have hpos : 1 ≤ vsum m V' := by omega
      obtain ⟨hgm, hg1, -⟩ := sel_spec m cs (costS m cs r') V' r' (exists_pos_of_vsum hpos)
      set g := sel m cs (costS m cs r') V' r' with hg
      have hgS : gS m cs (r' + 1) V' = g := by simp [gS, hg]
      have hTg : τ.nat (arrAddr 10 (τ.nat 401)) = g := by
        rw [(htab _).1]
        have := hT V' hV' hpos (by omega); simp only [arr_def] at this
        rw [h401, this, hvs, hr', hgS]
      have h4g : τ.nat (arrAddr 11 g) = 4 ^ g := by
        rw [(htab _).2]; have := hP4 g hgm; simpa using this
      have hbc := bcode_dec 4 m V' g hgm hg1
      have hvd := vsum_dec m V' g hgm hg1
      refine sp_seq (sp_nsubi (by norm_num) (by norm_num) (by rw [hM]; exact one_le_Mb n) ?_)
      refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nset (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
      refine sp_nsub (by norm_num) (by norm_num) (by norm_num) ?_
      refine ⟨⟨dec V' g, valid_dec hV' g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [arrAddr_ne_small', small_ne_arrAddr, hr']; omega
      · have hTg' : τ.nat (arrAddr 10 (bcode 4 m V')) = g := by rw [← h401]; exact hTg
        simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, hr', hTg', h4g, h401]
        omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, hr']; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, h405]
      · intro r hr1 hr2
        simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, hr'] at hr1 ⊢
        split_ifs with h
        · subst h
          rw [hasg r (by omega), hr', hTg]
          simp [asgS, hgS]
        · exact h15 r (by omega) hr2
      · intro r hr
        simp [arrAddr_ne_small', small_ne_arrAddr, hr'] at hr
        rw [hasg r (by omega), hr']
        simp [arrAddr_ne_small', small_ne_arrAddr, hr', asgS, show r ≠ r' by omega, hgS]
      · intro i
        simp [arrAddr_ne_small', small_ne_arrAddr, arrAddr_eq_arrAddr, htab i]
      · simp [arrAddr_ne_small', small_ne_arrAddr, hr']; omega
      · simp [arrAddr_ne_small', small_ne_arrAddr, hr']
    · rintro τ ⟨V', hV', hvs, h401, h402, h405, h15, hasg, htab, hclk⟩ hc
      simp only [Cond.eval, h405, not_lt, Nat.le_zero] at hc
      refine ⟨fun r => ?_, ?_⟩
      · simp only [arr_def, tick_nat]
        rw [h15 r (by omega) r.isLt]
        exact asg_canon G w ρ d hd r
      · simp only [tick_clk]
        have : 4 + 6 * k ≤ btCost n := by
          have hkn : k ≤ n := by have := n_eq ρ; omega
          unfold btCost
          have h1 : 1 ≤ (n + 1) ^ 8 := Nat.one_le_pow _ _ (by omega)
          have h2 : n + 1 ≤ (n + 1) ^ 8 := Nat.le_self_pow (by norm_num) _
          omega
        omega
  obtain ⟨σ₂, e, hcanon, hclk⟩ := hsp
  exact ⟨σ₂, e, hcanon, fun a ha => (exec_frame e).1 a (btP_NW ha), (exec_frame e).2.2 btP_noEmit, hclk⟩
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP
theorem clock_ok {n m k : ℕ} (hn : n = m + k) :
    (3 + 5 * m) + (4 + 6 * (m + 1)) + (2 + (3 * n + 10) * m) + (6 + 4 * (m * (m + k))) +
      (3 + 5 * m) + (2 + LB m k * k) ≤ pf n * 3 ^ m := by
  set N := n + 1 with hN
  set X := 3 ^ m with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by norm_num)
  have hm : m ≤ n := by omega
  have hk : k ≤ n := by omega
  have hN1 : 1 ≤ N := by omega
  have hPB : PB m k ≤ 158 * (N * N) := by
    unfold PB
    have : (82 + 26 * k) * m ≤ (82 + 26 * n) * n := Nat.mul_le_mul (by omega) hm
    nlinarith
  have hLB : LB m k ≤ 171 * (N * N) * X := by
    unfold LB
    have h1 : PB m k * X ≤ 158 * (N * N) * X := Nat.mul_le_mul_right _ hPB
    have h2 : 10 + 3 * m ≤ 13 * (N * N) * X := by
      have : 1 ≤ N * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : N * N ≤ N * N * X := Nat.le_mul_of_pos_right _ hX1
      nlinarith
    nlinarith
  have hLBk : LB m k * k ≤ 171 * (N * N * N) * X := by
    calc LB m k * k ≤ 171 * (N * N) * X * N := Nat.mul_le_mul hLB (by omega)
      _ = 171 * (N * N * N) * X := by ring
  have hrest : (3 + 5 * m) + (4 + 6 * (m + 1)) + (2 + (3 * n + 10) * m) + (6 + 4 * (m * (m + k))) +
      (3 + 5 * m) + 2 ≤ 59 * (N * N * N) * X := by
    have e1 : (3 * n + 10) * m ≤ (3 * n + 10) * n := Nat.mul_le_mul_left _ hm
    have e2 : m * (m + k) ≤ n * n := by rw [hn]; exact Nat.mul_le_mul_right _ (by omega)
    have e3 : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ hN1
    have e4 : N * N * N ≤ N * N * N * X := Nat.le_mul_of_pos_right _ hX1
    nlinarith
  have hpf : 230 * (N * N * N) * X ≤ pf n * X := by
    unfold pf
    apply Nat.mul_le_mul_right
    rw [← hN]
    have : N * N * N ≤ N ^ 12 := by
      calc N * N * N = N ^ 3 := by ring
        _ ≤ N ^ 12 := Nat.pow_le_pow_right hN1 (by norm_num)
    have : (230 : ℕ) ≤ 2 ^ 30 := by norm_num
    calc 230 * (N * N * N) ≤ 2 ^ 30 * N ^ 12 := Nat.mul_le_mul ‹_› ‹_›
      _ = _ := rfl
  nlinarith
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
set_option maxRecDepth 100000 in
theorem phase3P_wrN : ∀ x ∈ wrN phase3P, 300 ≤ x ∧ x < 400 := by decide
set_option maxRecDepth 100000 in
theorem phase3P_wrA : ∀ A ∈ wrA phase3P, 10 ≤ A ∧ A < 15 := by decide
theorem phase3P_noEmit : noEmit phase3P := by
  simp [phase3P, initP4, initRow, initLN, lnBody, initP2, initP3, dp, layerBody, passBody, process,
    procBody, candBody, btcost, btBody, pairCost, upd, lexUpd, inc, incBody, noEmit]
theorem phase3P_NW {a : ℕ} (h : ¬ Writes 300 400 [10, 11, 12, 13, 14] a) : NW phase3P a := by
  refine ⟨fun hm => h (Or.inl (phase3P_wrN a hm)), fun A hA i e => h (Or.inr ⟨A, ?_, i, e⟩)⟩
  have := phase3P_wrA A hA
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
theorem arr_ne_arr {A B i : ℕ} (hAB : A ≠ B) (hA : A < 64) (hB : B < 64) : ∀ j, arrAddr A i ≠ arrAddr B j :=
  fun j e => hAB ((arrAddr_inj hA hB).1 e).1
theorem small_ne_arr {a B : ℕ} (h : a < 1024) : ∀ j, a ≠ arrAddr B j :=
  fun _ e => by subst e; unfold arrAddr at h; omega
section inst
variable {n m k : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
  (ρ : Vertex m k ≃ Fin n)
theorem phase3P_sp (hk1 : 1 ≤ k) (σ₀ : HState) (hE : Enc σ₀ ρ) :
    Sp (ctxOf G w) phase3P σ₀ (fun σ => Post3 (ctxOf G w) btP G w ρ σ ∧
      σ.clk ≤ σ₀.clk + pf n * 3 ^ m) := by
  obtain ⟨e0, e1, e2, e3, e2', -, -⟩ := hE
  have hn := n_eq ρ
  have hB0 : Base ρ σ₀ := ⟨e0, e1, e2, e2', e3⟩
  unfold phase3P
  refine sp_seq (Sp.mono (initP4_spec G w hn σ₀ e2) ?_)
  rintro σ1 ⟨p4, f1, c1⟩
  have k1 : ∀ a, (a < 300 ∨ ∃ A i, (A = 2 ∨ A = 3 ∨ A = 12 ∨ A = 13) ∧ a = arrAddr A i) →
      σ1.nat a = σ₀.nat a := by
    rintro a (ha | ⟨A, i, hA, rfl⟩)
    · exact f1 a (Or.inl ha) (small_ne_arr (by omega))
    · exact f1 _ (Out_arr _ _) (arr_ne_arr (by omega) (by omega) (by norm_num))
  refine sp_seq (Sp.mono (initRow_spec G w hn σ1 (by rw [k1 1 (Or.inl (by norm_num)), e1])
    (by rw [k1 2 (Or.inl (by norm_num)), e2])) ?_)
  rintro σ2 ⟨r13, f2, c2⟩
  have k2 : ∀ a, (a < 300 ∨ ∃ A i, (A = 2 ∨ A = 3 ∨ A = 11 ∨ A = 12) ∧ a = arrAddr A i) →
      σ2.nat a = σ1.nat a := by
    rintro a (ha | ⟨A, i, hA, rfl⟩)
    · exact f2 a (Or.inl ha) (small_ne_arr (by omega))
    · exact f2 _ (Out_arr _ _) (arr_ne_arr (by omega) (by omega) (by norm_num))
  have hB2 : Base ρ σ2 := by
    refine ⟨?_, ?_, ?_, fun r => ?_, fun l => ?_⟩
    · rw [k2 0 (Or.inl (by norm_num)), k1 0 (Or.inl (by norm_num)), e0]
    · rw [k2 1 (Or.inl (by norm_num)), k1 1 (Or.inl (by norm_num)), e1]
    · rw [k2 2 (Or.inl (by norm_num)), k1 2 (Or.inl (by norm_num)), e2]
    · simp only [arr_def]
      rw [k2 _ (Or.inr ⟨2, _, by simp, rfl⟩), k1 _ (Or.inr ⟨2, _, by simp, rfl⟩)]
      have := e2' r; simpa using this
    · simp only [arr_def]
      rw [k2 _ (Or.inr ⟨3, _, by simp, rfl⟩), k1 _ (Or.inr ⟨3, _, by simp, rfl⟩)]
      have := e3 l; simpa using this
  refine sp_seq (Sp.mono (initLN_spec G w ρ σ2 hB2) ?_)
  rintro σ3 ⟨l13, f3, c3⟩
  have k3 : ∀ a, (a < 300 ∨ (∃ l, a = arrAddr 13 (2 * l)) ∨
      ∃ A i, (A = 2 ∨ A = 3 ∨ A = 11 ∨ A = 12) ∧ a = arrAddr A i) → σ3.nat a = σ2.nat a := by
    rintro a (ha | ⟨l, rfl⟩ | ⟨A, i, hA, rfl⟩)
    · exact f3 a (Or.inl ha) (fun l => small_ne_arr (B := 13) (by omega) _)
    · exact f3 _ (Out_arr _ _) (fun l' e => by
        have := ((arrAddr_inj (by norm_num) (by norm_num)).1 e).2; omega)
    · exact f3 _ (Out_arr _ _) (fun l' => arr_ne_arr (by omega) (by omega) (by norm_num) _)
  have h13m : σ3.nat (arrAddr 13 (2 * m)) = m * (m + k) := by
    rw [k3 _ (Or.inr (Or.inl ⟨m, rfl⟩)), r13 m le_rfl]
  refine sp_seq (Sp.mono (initP2_spec G w hn σ3
    (by rw [k3 2 (Or.inl (by norm_num)), hB2.2.2.1]) h13m) ?_)
  rintro σ4 ⟨p12, f4, c4⟩
  have k4 : ∀ a, (a < 300 ∨ ∃ A i, (A = 2 ∨ A = 3 ∨ A = 11 ∨ A = 13) ∧ a = arrAddr A i) →
      σ4.nat a = σ3.nat a := by
    rintro a (ha | ⟨A, i, hA, rfl⟩)
    · exact f4 a (Or.inl ha) (small_ne_arr (by omega))
    · exact f4 _ (Out_arr _ _) (arr_ne_arr (by omega) (by omega) (by norm_num))
  refine sp_seq (Sp.mono (initP3_spec G w hn σ4
    (by rw [k4 2 (Or.inl (by norm_num)), k3 2 (Or.inl (by norm_num)), hB2.2.2.1])) ?_)
  rintro σ5 ⟨p304, f5, c5⟩
  have k5 : ∀ a, (a < 300 ∨ ∃ A i, A < 64 ∧ a = arrAddr A i) → σ5.nat a = σ4.nat a := by
    rintro a (ha | ⟨A, i, hA, rfl⟩)
    · exact f5 a (Or.inl ha) (by omega)
    · exact f5 _ (Out_arr _ _) (by unfold arrAddr; omega)
  have hF5 : Fz ρ σ5 := by
    obtain ⟨b0, b1, b2, bR, bL⟩ := hB2
    have s : ∀ a, a < 300 → σ5.nat a = σ2.nat a := fun a ha => by
      rw [k5 a (Or.inl ha), k4 a (Or.inl ha), k3 a (Or.inl ha)]
    have sa : ∀ A i, (A = 2 ∨ A = 3 ∨ A = 11) → σ5.nat (arrAddr A i) = σ2.nat (arrAddr A i) :=
      fun A i hA => by
        rw [k5 _ (Or.inr ⟨A, i, by omega, rfl⟩), k4 _ (Or.inr ⟨A, i, by omega, rfl⟩),
          k3 _ (Or.inr (Or.inr ⟨A, i, by omega, rfl⟩))]
    refine ⟨⟨by rw [s 0 (by norm_num), b0], by rw [s 1 (by norm_num), b1], by rw [s 2 (by norm_num), b2],
      fun r => ?_, fun l => ?_⟩, ⟨fun l hl => ?_, fun l => ?_, fun e he => ?_⟩, fun l hl => ?_, p304⟩
    · simp only [arr_def] at bR ⊢; rw [sa 2 _ (by simp), bR]
    · simp only [arr_def] at bL ⊢; rw [sa 3 _ (by simp), bL]
    · simp only [arr_def]
      rw [k5 _ (Or.inr ⟨13, _, by norm_num, rfl⟩), k4 _ (Or.inr ⟨13, _, by simp, rfl⟩),
        k3 _ (Or.inr (Or.inl ⟨l, rfl⟩)), r13 l hl]
    · simp only [arr_def]
      rw [k5 _ (Or.inr ⟨13, _, by norm_num, rfl⟩), k4 _ (Or.inr ⟨13, _, by simp, rfl⟩), l13 l]
    · simp only [arr_def]
      rw [k5 _ (Or.inr ⟨12, _, by norm_num, rfl⟩), p12 e he]
    · simp only [arr_def]
      rw [sa 11 _ (by simp), k2 _ (Or.inr ⟨11, _, by simp, rfl⟩)]
      have := p4 l hl; simpa using this
  refine Sp.mono (dp_spec G w ρ σ5 hF5 hk1) ?_
  rintro σ6 ⟨dF, dT, dclk⟩
  obtain ⟨⟨-, d1, -, -, -⟩, -, dP4, -⟩ := dF
  refine ⟨post3_of G w ρ σ6 dT dP4 d1, ?_⟩
  have := clock_ok (k := k) hn
  omega
end inst
end
end PTSP.P3
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def phase3 : Stmt := P3.phase3P
def bt : Stmt := P3.btP
theorem phase3_pf : Phase3Spec phase3 bt := by
  intro n m k _ G w ρ hk1 _ σ₀ hE _
  rintro σ rfl
  obtain ⟨σ', e, hpost, hclk⟩ := P3.phase3P_sp G w ρ hk1 σ hE
  obtain ⟨hN, -, hO⟩ := P3.exec_frame e
  exact ⟨σ', e, hpost, fun a ha => hN a (P3.phase3P_NW ha), hO P3.phase3P_noEmit, hclk⟩
end
end PTSP

end


