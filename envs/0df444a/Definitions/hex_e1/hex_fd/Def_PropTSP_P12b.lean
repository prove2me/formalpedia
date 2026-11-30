-- Prove2me | Definitions.hex_e1.hex_fd.Def_PropTSP_P12b
-- name    : PropTSP_P12b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:09.174755+00:00
-- url     : https://prove2.me/theorems/e1fd9353-94c8-5134-8675-10c711eb8ee6
-- title:
--   Proportional TSP: independent set and relabelling phases
-- statement:
--   Verified HL implementation of phases 1 and 2 of the algorithm for Theorem 1.1 of Fang–Guo–Lu–Yao. Phase 1 tabulates the independent subsets of one half and scans the subsets of the other half to find a maximum independent set $R$, within $\mathrm{pf}(n)\,2^{\lceil n/2\rceil}$ steps. Phase 2 relabels the vertices into $L\sqcup R$ and emits $k=|R|$ followed by the certificate $R$.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_9c.hex_14.Def_PropTSP_P12a
import Definitions.hex_85.hex_11.Def_PropTSP_Base
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n))
theorem adjN_fin (a b : Fin n) : adjN G a.val b.val = decide (G.Adj a b) := by
  simp [adjN, a.2, b.2]
def avail (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u => n / 2 ≤ u.val ∧ ∀ x ∈ S1 (n := n) s, ¬ G.Adj x u)
def val (s : ℕ) : ℕ := (S1 (n := n) s).card + mis G (avail G s)
theorem S2_RN {T res V : ℕ} (hV : V < n)
    (h : ∀ j, res.testBit j = (T.testBit j && !(decide (j < n - n / 2) && adjN G V (n / 2 + j)))) :
    S2 (n := n) res = (S2 T).filter (fun u => ¬ G.Adj ⟨V, hV⟩ u) := by
  ext u
  have hu := u.2
  simp only [Finset.mem_filter, mem_S2, h]
  constructor
  · rintro ⟨h1, h2⟩
    have e : n / 2 + (u.val - n / 2) = u.val := by omega
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h2
    refine ⟨⟨h1, h2.1⟩, ?_⟩
    rcases h2.2 with h3 | h3
    · omega
    · rw [e] at h3
      have := adjN_fin G ⟨V, hV⟩ u
      simp only at this
      rw [this] at h3; simpa using h3
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have e : n / 2 + (u.val - n / 2) = u.val := by omega
    refine ⟨h1, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    refine ⟨h2, Or.inr ?_⟩
    rw [e]
    have := adjN_fin G ⟨V, hV⟩ u
    simp only at this
    rw [this]; simpa using h3
theorem mem_S2_bit {t i : ℕ} (hb : t.testBit i = true) (hi : n / 2 + i < n) :
    (⟨n / 2 + i, hi⟩ : Fin n) ∈ S2 (n := n) t := by
  rw [mem_S2]; simp [hb]
theorem nbrDel_eq {t i : ℕ} (hb : t.testBit i = true) (hi : n / 2 + i < n) :
    (S2 (n := n) (t - 2 ^ i)).filter (fun u => ¬ G.Adj ⟨n / 2 + i, hi⟩ u) =
      nbrDel G (S2 t) ⟨n / 2 + i, hi⟩ := by
  rw [S2_sub hb hi]
  ext u
  simp only [nbrDel, Finset.mem_erase, Finset.mem_filter]
  tauto
theorem tab_step {t i res : ℕ} (hb : t.testBit i = true) (hi : n / 2 + i < n)
    (hres : S2 (n := n) res = (S2 (n := n) (t - 2 ^ i)).filter
      (fun u => ¬ G.Adj ⟨n / 2 + i, hi⟩ u)) :
    mis G (S2 (n := n) t) = max (mis G (S2 (n := n) (t - 2 ^ i))) (1 + mis G (S2 (n := n) res)) := by
  rw [hres, nbrDel_eq G hb hi, S2_sub hb hi]
  exact mis_rec G _ _ (mem_S2_bit hb hi)
theorem S2_CT {c s : ℕ}
    (hc : ∀ j, c.testBit j = true ↔ (j < n - n / 2 ∧
      ∀ x < n / 2, s.testBit x = true → adjN G x (n / 2 + j) = false)) :
    S2 (n := n) c = avail G s := by
  ext u
  have hu := u.2
  simp only [mem_S2, avail, Finset.mem_filter, Finset.mem_univ, true_and, hc]
  constructor
  · rintro ⟨h1, -, h3⟩
    have e : n / 2 + (u.val - n / 2) = u.val := by omega
    simp only [e] at h3
    refine ⟨h1, fun x hx => ?_⟩
    rw [mem_S1] at hx
    have := h3 x.val hx.1 hx.2
    rw [adjN_fin] at this; simpa using this
  · rintro ⟨h1, h3⟩
    have e : n / 2 + (u.val - n / 2) = u.val := by omega
    simp only [e]
    refine ⟨h1, by omega, fun x hx hb => ?_⟩
    have hxn : x < n := by omega
    have := h3 ⟨x, hxn⟩ (by rw [mem_S1]; exact ⟨hx, hb⟩)
    have e2 := adjN_fin G ⟨x, hxn⟩ u
    simp only at e2
    rw [e2]; simpa using this
theorem PC_card (s : ℕ) :
    ((Finset.range (n / 2)).filter (fun x => s.testBit x)).card = (S1 (n := n) s).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Fin.valEmbedding_apply, mem_S1]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
theorem IND_iff (s : ℕ) :
    (∃ x < n / 2, ∃ y < n / 2, BadP G s x y) ↔ ¬ Independent G (S1 (n := n) s) := by
  constructor
  · rintro ⟨x, hx, y, hy, h1, h2, h3⟩ hI
    have hxn : x < n := by omega
    have hyn : y < n := by omega
    have := hI ⟨x, hxn⟩ (by rw [mem_S1]; exact ⟨hx, h1⟩) ⟨y, hyn⟩ (by rw [mem_S1]; exact ⟨hy, h2⟩)
    have e := adjN_fin G ⟨x, hxn⟩ ⟨y, hyn⟩
    simp only at e
    rw [e] at h3; simp at h3; exact this h3
  · intro hI
    simp only [Independent, not_forall, not_not] at hI
    obtain ⟨x, hx, y, hy, hxy⟩ := hI
    rw [mem_S1] at hx hy
    refine ⟨x.val, hx.1, y.val, hy.1, hx.2, hy.2, ?_⟩
    rw [adjN_fin]; simpa using hxy
theorem S1_lt {s : ℕ} {x : Fin n} (hx : x ∈ S1 (n := n) s) : x.val < n / 2 := (mem_S1.1 hx).1
theorem disj_S1_avail (s : ℕ) (R : Finset (Fin n)) (hR : ∀ u ∈ R, n / 2 ≤ u.val) :
    Disjoint (S1 (n := n) s) R := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  have := S1_lt hu; have := hR u hu'; omega
theorem indep_union (s : ℕ) (R : Finset (Fin n)) (hI : Independent G (S1 (n := n) s))
    (hR : Independent G R) (hRa : R ⊆ avail G s) : Independent G (S1 (n := n) s ∪ R) := by
  intro x hx y hy
  rw [Finset.mem_union] at hx hy
  have hav : ∀ u ∈ R, ∀ x ∈ S1 (n := n) s, ¬ G.Adj x u := fun u hu => by
    have := hRa hu; simp only [avail, Finset.mem_filter] at this; exact this.2.2
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hI x hx y hy
  · exact hav y hy x hx
  · intro h; exact hav x hx y hy h.symm
  · exact hR x hx y hy
theorem val_le (s : ℕ) (hI : Independent G (S1 (n := n) s)) : val G s ≤ mis G Finset.univ := by
  obtain ⟨R, hR, hRi, hRc⟩ := mis_attained G (avail G s)
  have hR2 : ∀ u ∈ R, n / 2 ≤ u.val := fun u hu => by
    have := hR hu; simp only [avail, Finset.mem_filter] at this; exact this.2.1
  have := mis_le G (Finset.subset_univ _) (indep_union G s R hI hRi hR)
  rw [Finset.card_union_of_disjoint (disj_S1_avail s R hR2), hRc] at this
  exact this
theorem val_ge : ∃ s < 2 ^ (n / 2), Independent G (S1 (n := n) s) ∧ mis G Finset.univ ≤ val G s := by
  obtain ⟨S, -, hSi, hSc⟩ := mis_attained G Finset.univ
  let A := S.filter (fun v => v.val < n / 2)
  let B := S.filter (fun v => ¬ v.val < n / 2)
  have hA : ∀ v ∈ A, v.val < n / 2 := fun v hv => (Finset.mem_filter.1 hv).2
  refine ⟨lowCode A, lowCode_lt A hA, ?_, ?_⟩
  · rw [S1_lowCode A hA]; exact indep_mono G (Finset.filter_subset _ _) hSi
  · unfold val
    rw [S1_lowCode A hA, ← hSc]
    have hB : B ⊆ avail G (lowCode A) := by
      intro u hu
      have hu' := Finset.mem_filter.1 hu
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, fun x hx => ?_⟩
      rw [S1_lowCode A hA] at hx
      exact hSi x (Finset.mem_filter.1 hx).1 u hu'.1
    have h1 := mis_le G hB (indep_mono G (Finset.filter_subset _ _) hSi)
    have h2 : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
    omega
def RecInv (bS Tc : ℕ) (R2 : Finset (Fin n)) : Prop :=
  (∀ u ∈ R2, n / 2 ≤ u.val) ∧ Independent G (S1 (n := n) bS ∪ R2) ∧
  (∀ u ∈ R2, ∀ u' ∈ S2 (n := n) Tc, ¬ G.Adj u u') ∧ Disjoint R2 (S2 (n := n) Tc) ∧
  S2 (n := n) Tc ⊆ avail G bS ∧ R2.card + mis G (S2 (n := n) Tc) = mis G (avail G bS)
theorem RecInv_init (bS c : ℕ) (hI : Independent G (S1 (n := n) bS))
    (hc : S2 (n := n) c = avail G bS) : RecInv G bS c ∅ :=
  ⟨by simp, by simpa using hI, by simp, by simp, by rw [hc], by simp [hc]⟩
theorem indep_insert {T : Finset (Fin n)} {v : Fin n} (hT : Independent G T)
    (hv : ∀ x ∈ T, ¬ G.Adj x v) : Independent G (insert v T) := by
  intro x hx y hy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact G.irrefl
  · intro h; exact hv y hy h.symm
  · exact hv x hx
  · exact hT x hx y hy
theorem RecInv_then {bS Tc i : ℕ} {R2 : Finset (Fin n)} (h : RecInv G bS Tc R2)
    (hb : Tc.testBit i = true) (hi : n / 2 + i < n)
    (hle : mis G (S2 (n := n) Tc) ≤ mis G (S2 (n := n) (Tc - 2 ^ i))) :
    RecInv G bS (Tc - 2 ^ i) R2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hsub : S2 (n := n) (Tc - 2 ^ i) ⊆ S2 Tc := by
    rw [S2_sub hb hi]; exact Finset.erase_subset _ _
  have hm := mis_mono G hsub
  refine ⟨h1, h2, fun u hu u' hu' => h3 u hu u' (hsub hu'), ?_, hsub.trans h5, by omega⟩
  exact Finset.disjoint_of_subset_right hsub h4
theorem RecInv_else {bS Tc i res : ℕ} {R2 : Finset (Fin n)} (h : RecInv G bS Tc R2)
    (hb : Tc.testBit i = true) (hi : n / 2 + i < n)
    (hI : Independent G (S1 (n := n) bS))
    (hres : S2 (n := n) res = (S2 (n := n) (Tc - 2 ^ i)).filter
      (fun u => ¬ G.Adj ⟨n / 2 + i, hi⟩ u))
    (hlt : mis G (S2 (n := n) (Tc - 2 ^ i)) < mis G (S2 (n := n) Tc)) :
    RecInv G bS res (insert ⟨n / 2 + i, hi⟩ R2) ∧ (⟨n / 2 + i, hi⟩ : Fin n) ∉ R2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set v : Fin n := ⟨n / 2 + i, hi⟩ with hv
  have hvT : v ∈ S2 (n := n) Tc := mem_S2_bit hb hi
  have hvR : v ∉ R2 := fun h => Finset.disjoint_left.1 h4 h hvT
  have hrec := tab_step G hb hi hres
  have hnd : S2 (n := n) res = nbrDel G (S2 Tc) v := by rw [hres, nbrDel_eq G hb hi]
  have hsub : S2 (n := n) res ⊆ S2 Tc := by rw [hnd]; exact Finset.filter_subset _ _
  have hvA := h5 hvT
  simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
  refine ⟨⟨?_, ?_, ?_, ?_, hsub.trans h5, ?_⟩, hvR⟩
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · simp [hv]
    · exact h1 u hu
  · rw [Finset.union_insert]
    apply indep_insert G h2
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hvA.2 x hx
    · exact h3 x hx v hvT
  · intro u hu u' hu'
    rw [hnd] at hu'
    simp only [nbrDel, Finset.mem_filter] at hu'
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hu'.2.2
    · exact h3 u hu u' hu'.1
  · rw [Finset.disjoint_insert_left]
    refine ⟨fun h => ?_, Finset.disjoint_of_subset_right hsub h4⟩
    rw [hnd] at h; simp [nbrDel] at h
  · rw [Finset.card_insert_of_notMem hvR]
    have : mis G (S2 (n := n) Tc) = 1 + mis G (S2 (n := n) res) := by
      rw [hrec] at hlt ⊢; omega
    omega
theorem RecInv_final {bS : ℕ} {R2 : Finset (Fin n)} (h : RecInv G bS 0 R2)
    (hval : val G bS = mis G Finset.univ) :
    Independent G (S1 (n := n) bS ∪ R2) ∧ (S1 (n := n) bS ∪ R2).card = mis G Finset.univ ∧
      R2.card = mis G (avail G bS) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [S2_zero, mis_empty] at h6
  refine ⟨h2, ?_, by omega⟩
  rw [Finset.card_union_of_disjoint (disj_S1_avail bS R2 h1), ← hval, val]; omega
theorem isMIS_of {R : Finset (Fin n)} (hI : Independent G R) (hc : R.card = mis G Finset.univ) :
    IsMIS G R :=
  ⟨hI, fun S hS => hc ▸ mis_le G (Finset.subset_univ _) hS⟩
end
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
theorem arr_setN_var (σ : HState) {x v A i : ℕ} (hx : x < 1024) :
    (σ.setN x v).arr A i = σ.arr A i := by
  simp only [arr_def, setN_nat]; rw [if_neg (arrAddr_ne_var hx)]
theorem arr_tick (σ : HState) (A i : ℕ) : σ.tick.arr A i = σ.arr A i := rfl
theorem arr_setN_arr (σ : HState) {A i A' i' v : ℕ} (hA : A < 64) (hA' : A' < 64) :
    (σ.setN (arrAddr A i) v).arr A' i' = if A' = A ∧ i' = i then v else σ.arr A' i' := by
  simp only [arr_def, setN_nat]
  by_cases h : A' = A ∧ i' = i
  · rw [if_pos ((arrAddr_inj hA' hA).2 h), if_pos h]
  · rw [if_neg (fun e => h ((arrAddr_inj hA' hA).1 e)), if_neg h]
theorem Agr.arr {lo hi : ℕ} {σ τ : HState} (h : Agr lo hi σ τ) (hhi : hi ≤ 1024) (A i : ℕ) :
    τ.arr A i = σ.arr A i := by
  simp only [arr_def]; exact h _ (Or.inr (by unfold arrAddr; omega))
structure Base (n : ℕ) (σ : HState) : Prop where
  h0 : σ.nat 0 = n
  h101 : σ.nat 101 = n / 2
  h102 : σ.nat 102 = n - n / 2
  h103 : σ.nat 103 = 2 ^ (n / 2)
  h104 : σ.nat 104 = 2 ^ (n - n / 2)
  h100 : σ.nat 100 = 0
  h109 : σ.nat 109 = 1
  hout : σ.out = []
theorem Base.of_eq {n : ℕ} {σ τ : HState} (h : Base n σ)
    (hs : ∀ a, (a = 0 ∨ (100 ≤ a ∧ a ≤ 104) ∨ a = 109) → τ.nat a = σ.nat a)
    (ho : τ.out = σ.out) : Base n τ :=
  ⟨by rw [hs 0 (by omega), h.h0], by rw [hs 101 (by omega), h.h101],
   by rw [hs 102 (by omega), h.h102], by rw [hs 103 (by omega), h.h103],
   by rw [hs 104 (by omega), h.h104], by rw [hs 100 (by omega), h.h100],
   by rw [hs 109 (by omega), h.h109], by rw [ho, h.hout]⟩
theorem Base.agr {n lo hi : ℕ} {σ τ : HState} (h : Base n σ) (hag : Agr lo hi σ τ)
    (hlo : 109 < lo) (ho : τ.out = σ.out) : Base n τ :=
  h.of_eq (fun a ha => hag a (by omega)) ho
theorem Base.setN {n x v : ℕ} {σ : HState} (h : Base n σ)
    (hx : x ≠ 0 ∧ (x < 100 ∨ 104 < x) ∧ x ≠ 109) : Base n (σ.setN x v).tick :=
  h.of_eq (fun a ha => by simp only [tick_nat, setN_nat]; rw [if_neg (by omega)]) rfl
theorem Base.tick {n : ℕ} {σ : HState} (h : Base n σ) : Base n σ.tick := h.of_eq (fun _ _ => rfl) rfl
theorem Base.setA {n A i v : ℕ} {σ : HState} (h : Base n σ) :
    Base n (σ.setN (arrAddr A i) v).tick :=
  h.of_eq (fun a ha => by
    simp only [tick_nat, setN_nat]; rw [if_neg (by unfold arrAddr; omega)]) rfl
theorem Base.M {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ} :
    (ctxOf G w).M = Mb n := rfl
theorem mis_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : mis G T ≤ n :=
  (mis_le_card G T).trans (by simpa using Finset.card_le_univ T)
theorem nb_lt_two_pow {n : ℕ} : n - n / 2 < 2 ^ (n - n / 2) := Nat.lt_two_pow_self
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
def SBODY : Stmt :=
  .seq (.ncopy 199 106) (.seq IND (.ite (.nlt 100 145)
    (.seq CT (.seq PC (.seq (.nget 190 5 160) (.seq (.nadd 190 190 182)
      (.ite (.nle 191 190) (.seq (.ncopy 191 190) (.ncopy 192 106)) .skip))))) .skip))
def SCAN : Stmt := .seq (.nconst 191 0) (.seq (.nconst 192 0) (forUp 106 103 SBODY))
theorem scan_cost (n : ℕ) :
    9 + (4 + n * (n * (9 * n + 23) + 4)) + (7 + 3 * n + n * (3 * n + 16 + n * (9 * n + 20))) +
      (3 + n * (3 * n + 9)) ≤ 60 * (n + 1) ^ 3 := by
  ring_nf; omega
theorem indep_S1_zero {n : ℕ} (G : SimpleGraph (Fin n)) : Independent G (S1 (n := n) 0) := by
  intro x hx; simp [mem_S1] at hx
set_option maxHeartbeats 2000000 in
theorem SCAN_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (σ : HState)
    (hB : Base n σ) (hT : ∀ t < 2 ^ (n - n / 2), σ.arr 5 t = mis G (S2 (n := n) t)) :
    HT (ctxOf G w) (fun τ => τ = σ) SCAN (fun τ => Base n τ ∧ (∀ A i, τ.arr A i = σ.arr A i) ∧
      τ.nat 192 < 2 ^ (n / 2) ∧ Independent G (S1 (n := n) (τ.nat 192)) ∧
      val G (τ.nat 192) = mis G Finset.univ ∧
      τ.clk ≤ σ.clk + 4 + 2 ^ (n / 2) * (60 * (n + 1) ^ 3)) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hP : 2 ^ (n / 2) ≤ Mb n := Mb_pow (by omega)
  have hmu := mis_le_n G Finset.univ
  unfold SCAN
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine (HT.forUp (by omega) (by omega) (2 ^ (n / 2))
    (fun s τ => τ.nat 106 = s ∧ Base n τ ∧ (∀ A i, τ.arr A i = σ.arr A i) ∧ τ.nat 191 ≤ n ∧
      (∀ s' < s, Independent G (S1 (n := n) s') → val G s' ≤ τ.nat 191) ∧
      ((s = 0 ∧ τ.nat 191 = 0) ∨ (τ.nat 192 < s ∧ Independent G (S1 (n := n) (τ.nat 192)) ∧
        val G (τ.nat 192) = τ.nat 191)) ∧
      τ.clk ≤ σ.clk + 3 + s * (60 * (n + 1) ^ 3)) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro t τ h; exact ⟨h.1, h.2.1.h103⟩
  · intro s hs τ ⟨i1, iB, iA, i2, i3, i4, i5⟩
    have fin : ∀ Z : HState, Z.nat 106 = s → Base n Z → (∀ A i, Z.arr A i = σ.arr A i) →
        Z.nat 191 ≤ n → (∀ s' < s + 1, Independent G (S1 (n := n) s') → val G s' ≤ Z.nat 191) →
        (Z.nat 192 < s + 1 ∧ Independent G (S1 (n := n) (Z.nat 192)) ∧
          val G (Z.nat 192) = Z.nat 191) →
        Z.clk ≤ τ.clk + 8 + (4 + n * (n * (9 * n + 23) + 4)) +
          (7 + 3 * n + n * (3 * n + 16 + n * (9 * n + 20))) + (3 + n * (3 * n + 9)) →
        (Z.nat 106 = s ∧ s + 1 ≤ (ctxOf G w).M ∧
          ((Z.setN 106 (s + 1)).tick.nat 106 = s + 1 ∧ Base n (Z.setN 106 (s + 1)).tick ∧
          (∀ A i, (Z.setN 106 (s + 1)).tick.arr A i = σ.arr A i) ∧
          (Z.setN 106 (s + 1)).tick.nat 191 ≤ n ∧
          (∀ s' < s + 1, Independent G (S1 (n := n) s') →
            val G s' ≤ (Z.setN 106 (s + 1)).tick.nat 191) ∧
          ((s + 1 = 0 ∧ (Z.setN 106 (s + 1)).tick.nat 191 = 0) ∨
            ((Z.setN 106 (s + 1)).tick.nat 192 < s + 1 ∧
            Independent G (S1 (n := n) ((Z.setN 106 (s + 1)).tick.nat 192)) ∧
            val G ((Z.setN 106 (s + 1)).tick.nat 192) = (Z.setN 106 (s + 1)).tick.nat 191)) ∧
          (Z.setN 106 (s + 1)).tick.clk ≤ σ.clk + 3 + (s + 1) * (60 * (n + 1) ^ 3))) := by
      intro Z z1 zB zA z2 z3 z4 z5
      have hs' : s + 1 ≤ Mb n := by omega
      refine ⟨z1, by rw [hM]; omega, by simp, zB.setN (by omega), ?_, by simpa using z2,
        by simpa using z3, Or.inr (by simpa using z4), ?_⟩
      · intro A i; rw [arr_tick, arr_setN_var _ (by omega)]; exact zA A i
      · simp only [tick_clk, setN_clk]
        have := scan_cost n
        rw [add_mul, one_mul]
        generalize s * (60 * (n + 1) ^ 3) = P at *
        generalize n * (n * (9 * n + 23) + 4) = Q at *
        generalize n * (3 * n + 16 + n * (9 * n + 20)) = R at *
        generalize n * (3 * n + 9) = U at *
        omega
    apply HT.wp_seq
    simp only [wp]
    refine ⟨by omega, by omega, ?_⟩
    refine HT.bind (IND_spec G w _ (by simp [iB.h0]) (by simp [iB.h101])
      (by simp [i1]; omega)) ?_
    rintro X2 ⟨⟨d1, d2⟩, dag, dout⟩
    simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, tick_clk, setN_clk, i1] at d1 d2
    have ag2 : Agr 110 200 τ X2 := (Agr.setNt (lo := 110) (hi := 200) _ (by omega)).trans
      (Agr.mono (lo := 145) (hi := 160) dag (by omega) (by omega))
    have x106 : X2.nat 106 = s := by rw [ag2 106 (by omega), i1]
    have x199 : X2.nat 199 = s := by rw [dag 199 (by omega)]; simp [i1]
    have xB : Base n X2 := iB.agr ag2 (by omega) (by rw [dout]; simp)
    have xA : ∀ A i, X2.arr A i = σ.arr A i := fun A i => by rw [ag2.arr (by omega), iA]
    have x191 : X2.nat 191 = τ.nat 191 := by rw [dag 191 (by omega)]; simp
    have x192 : X2.nat 192 = τ.nat 192 := by rw [dag 192 (by omega)]; simp
    have ag2' : Agr 110 200 τ X2 := ag2
    clear ag2
    apply HT.ite' (by simp only [Cond.wf]; omega)
    · intro hind
      simp only [Cond.eval, xB.h100, d1] at hind
      have hI : Independent G (S1 (n := n) s) := by
        rw [← not_not (a := Independent _ _), ← IND_iff]
        intro h; simp [h] at hind
      refine HT.bind (CT_spec G w _ xB.tick.h0 xB.tick.h101 xB.tick.h102
        (by simp [x199]; omega)) ?_
      rintro X3 ⟨⟨c1, c2, c3⟩, cag, cout⟩
      simp only [tick_nat, tick_clk, x199] at c1 c3
      have y199 : X3.nat 199 = s := by rw [cag 199 (by omega)]; exact x199
      have y3B : Base n X3 := xB.tick.agr cag (by omega) cout
      refine HT.bind (PC_spec G w X3 y3B.h101 (by rw [y199]; omega)) ?_
      rintro X4 ⟨⟨q1, q2⟩, qag, qout⟩
      rw [y199, PC_card] at q1
      have ag4 : Agr 110 200 τ X4 :=
        (ag2'.trans ((Agr.mono (lo := 120) (hi := 169) cag (by omega) (by omega)))).trans
          (Agr.mono (lo := 182) (hi := 188) qag (by omega) (by omega))
      have z160 : X4.nat 160 = X3.nat 160 := qag 160 (by omega)
      have hav : S2 (n := n) (X3.nat 160) = avail G s := S2_CT G c1
      have harr : X4.arr 5 (X4.nat 160) = mis G (avail G s) := by
        rw [ag4.arr (by omega), iA, z160, hT _ c2, hav]
      have zB : Base n X4 := y3B.agr qag (by omega) qout
      have z106 : X4.nat 106 = s := by rw [ag4 106 (by omega), i1]
      have z191 : X4.nat 191 = τ.nat 191 := by
        rw [qag 191 (by omega), cag 191 (by omega)]; exact x191
      have z192 : X4.nat 192 = τ.nat 192 := by
        rw [qag 192 (by omega), cag 192 (by omega)]; exact x192
      have zA : ∀ A i, X4.arr A i = σ.arr A i := fun A i => by rw [ag4.arr (by omega), iA]
      have hvl := val_le G s hI
      have hv : X4.arr 5 (X4.nat 160) + X4.nat 182 = val G s := by
        rw [harr, q1, val]; ring
      have hclk4 : X4.clk ≤ τ.clk + 3 + (4 + n * (n * (9 * n + 23) + 4)) +
          (7 + 3 * n + n * (3 * n + 16 + n * (9 * n + 20))) + (3 + n * (3 * n + 9)) := by
        omega
      apply HT.of_wp
      simp only [wp]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_,
        by simp only [Cond.wf]; omega, ?_, ?_⟩
      · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [harr, q1, hM]
        have := Finset.card_le_univ (S1 (n := n) s); simp at this
        have := mis_le_n G (avail G s); omega
      · intro hle
        simp only [Cond.eval, setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, z191] at hle
        rw [hv] at hle
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        apply fin
        · simp [z106]
        · exact ((((zB.setN (by omega)).setN (by omega)).tick.setN (by omega)).setN (by omega))
        · intro A i
          simp only [arr_tick, arr_setN_var _ (by omega : 192 < 1024),
            arr_setN_var _ (by omega : 191 < 1024), arr_setN_var _ (by omega : 190 < 1024)]
          exact zA A i
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [hv]; omega
        · intro s' hs' hI'
          simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [hv]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with h | rfl
          · have := i3 s' h hI'; omega
          · exact le_rfl
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, z106]
          rw [hv]; exact ⟨by omega, hI, rfl⟩
        · simp only [tick_clk, setN_clk]; omega
      · intro hle
        simp only [Cond.eval, setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, z191] at hle
        rw [hv] at hle
        apply fin
        · simp [z106]
        · exact (((zB.setN (by omega)).setN (by omega)).tick)
        · intro A i
          simp only [arr_tick, arr_setN_var _ (by omega : 190 < 1024)]
          exact zA A i
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, z191]; exact i2
        · intro s' hs' hI'
          simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, z191]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with h | rfl
          · exact i3 s' h hI'
          · omega
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, z191, z192]
          rcases i4 with ⟨rfl, h0⟩ | ⟨h1, h2, h3⟩
          · omega
          · exact ⟨by omega, h2, h3⟩
        · simp only [tick_clk, setN_clk]; omega
    · intro hind
      simp only [Cond.eval, xB.h100, d1] at hind
      have hI : ¬ Independent G (S1 (n := n) s) := by
        rw [← IND_iff]; by_contra h; simp [h] at hind
      apply HT.rfl_of
      apply fin
      · simp [x106]
      · exact xB.tick
      · intro A i; rw [arr_tick]; exact xA A i
      · simp only [tick_nat, x191]; exact i2
      · intro s' hs' hI'
        simp only [tick_nat, x191]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with h | rfl
        · exact i3 s' h hI'
        · exact absurd hI' hI
      · simp only [tick_nat, x191, x192]
        rcases i4 with ⟨rfl, h0⟩ | ⟨h1, h2, h3⟩
        · exact absurd (indep_S1_zero G) hI
        · exact ⟨by omega, h2, h3⟩
      · simp only [tick_clk]
        have : X2.clk ≤ τ.clk + 6 + n * (n * (9 * n + 23) + 4) := by omega
        omega
  · refine ⟨by simp, ((hB.setN (by omega)).setN (by omega)).setN (by omega), ?_, by simp,
      fun s' h => absurd h (by omega), Or.inl ⟨rfl, by simp⟩, by simp⟩
    intro A i
    simp only [arr_tick, arr_setN_var _ (by omega : 106 < 1024),
      arr_setN_var _ (by omega : 192 < 1024), arr_setN_var _ (by omega : 191 < 1024)]
  · rintro σ' ⟨τ, ⟨i1, iB, iA, i2, i3, i4, i5⟩, rfl⟩
    have hpos : 0 < 2 ^ (n / 2) := Nat.two_pow_pos _
    rcases i4 with ⟨h, -⟩ | ⟨h1, h2, h3⟩
    · omega
    obtain ⟨s', hs', hI', hge⟩ := val_ge G
    have := i3 s' hs' hI'
    have := val_le G _ h2
    refine ⟨iB.tick, fun A i => iA A i, h1, h2, by simp only [tick_nat]; omega, ?_⟩
    simp only [tick_clk]; omega
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
def REC1 : Stmt :=
  .seq (.ncopy 199 192) (.seq (forUp 107 101 (.seq (TB 112 199 107)
      (.ite (.nlt 100 112) (.nset 1 107 109) .skip)))
    (.seq PC (.seq (.ncopy 1 182) (.seq CT (.ncopy 129 160)))))
theorem rec1_cost (n : ℕ) :
    6 + n * (3 * n + 10) + (3 + n * (3 * n + 9)) +
      (7 + 3 * n + n * (3 * n + 16 + n * (9 * n + 20))) ≤ 60 * (n + 1) ^ 3 := by
  ring_nf; omega
set_option maxHeartbeats 2000000 in
theorem REC1_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (σ : HState)
    (hB : Base n σ) (hbS : σ.nat 192 < 2 ^ (n / 2)) (h1 : ∀ v, σ.arr 1 v = 0) :
    HT (ctxOf G w) (fun τ => τ = σ) REC1 (fun τ => Base n τ ∧
      (∀ A < 64, A ≠ 1 → ∀ i, τ.arr A i = σ.arr A i) ∧
      (∀ v, τ.arr 1 v = if v < n / 2 ∧ (σ.nat 192).testBit v then 1 else 0) ∧
      τ.nat 1 = (S1 (n := n) (σ.nat 192)).card ∧ τ.nat 192 = σ.nat 192 ∧
      S2 (n := n) (τ.nat 129) = avail G (σ.nat 192) ∧ τ.nat 129 < 2 ^ (n - n / 2) ∧
      τ.clk ≤ σ.clk + 60 * (n + 1) ^ 3) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hP : 2 ^ (n / 2) ≤ Mb n := Mb_pow (by omega)
  set bS := σ.nat 192 with hbSdef
  unfold REC1
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine HT.bind (HT.forUp (by omega) (by omega) (n / 2)
    (fun x τ => τ.nat 107 = x ∧ Base n τ ∧ τ.nat 199 = bS ∧ τ.nat 192 = bS ∧
      (∀ A < 64, A ≠ 1 → ∀ i, τ.arr A i = σ.arr A i) ∧
      (∀ v, τ.arr 1 v = if v < x ∧ bS.testBit v then 1 else 0) ∧
      τ.clk ≤ σ.clk + 2 + x * (3 * n + 10)) ?_ ?_ ?_ (Nat.zero_le _)) ?_
  · intro x τ h; exact ⟨h.1, h.2.1.h101⟩
  · intro x hx τ ⟨i1, iB, i2, i3, iA, i4, i5⟩
    refine HT.bind (HT.frameR (InR_TB _ _ _) (TB_spec 112 199 107 (by omega) (by omega)
      (by omega) (by omega) (by omega) τ.tick (by simp [i2, hM]; omega)
      (by simp [i1, hM]; omega))) ?_
    rintro X ⟨⟨b1, b2⟩, fX, oX⟩
    simp only [tick_nat, tick_clk, i1, i2] at b1 b2
    have aX : Agr 110 200 τ X := fun a ha => fX a (by omega)
    have xB : Base n X := iB.agr aX (by omega) (by rw [oX]; rfl)
    have x107 : X.nat 107 = x := by rw [fX 107 (by omega)]; exact i1
    have x199 : X.nat 199 = bS := by rw [fX 199 (by omega)]; exact i2
    have x192 : X.nat 192 = bS := by rw [fX 192 (by omega)]; exact i3
    have xA : ∀ A i, X.arr A i = τ.arr A i := fun A i => aX.arr (by omega) A i
    apply HT.ite' (by simp only [Cond.wf]; omega)
    · intro hb
      simp only [Cond.eval, xB.h100, b1] at hb
      have bx : bS.testBit x = true := by by_contra h; simp [h] at hb
      apply HT.of_wp
      simp only [wp]
      refine ⟨by omega, by omega, by omega, ?_⟩
      refine ⟨by simp only [tick_nat, setN_nat]; rw [if_neg (by unfold arrAddr; omega), x107],
        by rw [hM]; omega, by simp, xB.tick.setA.setN (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [tick_nat, setN_nat]
        rw [if_neg (by omega), if_neg (by unfold arrAddr; omega), x199]
      · simp only [tick_nat, setN_nat]
        rw [if_neg (by omega), if_neg (by unfold arrAddr; omega), x192]
      · intro A hA' hA i
        rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_arr _ (by omega) (by omega),
          if_neg (fun h => hA h.1), arr_tick, xA, iA A hA' hA]
      · intro v
        rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_arr _ (by omega) (by omega)]
        simp only [tick_nat, x107, xB.h109]
        by_cases hv : v = x
        · subst hv; simp [bx]
        · rw [if_neg (fun h => hv h.2), arr_tick, xA, i4 v]
          have : (v < x + 1) ↔ v < x := by omega
          simp only [this]
      · simp only [tick_clk, setN_clk]
        rw [add_mul, one_mul]
        generalize x * (3 * n + 10) = P at *
        omega
    · intro hb
      simp only [Cond.eval, xB.h100, b1] at hb
      have bx : bS.testBit x = false := by by_contra h; simp at h; simp [h] at hb
      apply HT.rfl_of
      refine ⟨by simp [x107], by rw [hM]; omega, by simp, xB.tick.setN (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [tick_nat, setN_nat]; rw [if_neg (by omega), x199]
      · simp only [tick_nat, setN_nat]; rw [if_neg (by omega), x192]
      · intro A hA' hA i
        rw [arr_tick, arr_setN_var _ (by omega), arr_tick, xA, iA A hA' hA]
      · intro v
        rw [arr_tick, arr_setN_var _ (by omega), arr_tick, xA, i4 v]
        by_cases hv : v = x
        · subst hv; simp [bx]
        · have : (v < x + 1) ↔ v < x := by omega
          simp only [this]
      · simp only [tick_clk, setN_clk]
        rw [add_mul, one_mul]
        generalize x * (3 * n + 10) = P at *
        omega
  · refine ⟨by simp, (hB.setN (by omega)).setN (by omega), by simp [hbSdef], by simp [hbSdef],
      ?_, ?_, by simp⟩
    · intro A hA' hA i
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega)]
    · intro v
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega), h1 v]; simp
  · rintro σ1 ⟨τ, ⟨i1, iB, i2, i3, iA, i4, i5⟩, rfl⟩
    refine HT.bind (PC_spec G w τ.tick iB.tick.h101 (by simp [i2]; omega)) ?_
    rintro X ⟨⟨p1, p2⟩, pag, pout⟩
    simp only [tick_nat, tick_clk, i2, PC_card] at p1 p2
    have pB : Base n X := iB.tick.agr pag (by omega) pout
    apply HT.wp_seq
    simp only [wp]
    refine ⟨by omega, by omega, ?_⟩
    have x199 : X.nat 199 = bS := by rw [pag 199 (by omega)]; exact i2
    have qB : Base n (X.setN 1 (X.nat 182)).tick := pB.setN (by omega)
    refine HT.bind (CT_spec G w _ qB.h0 qB.h101 qB.h102 (by simp [x199]; omega)) ?_
    rintro Y ⟨⟨c1, c2, c3⟩, cag, cout⟩
    simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, x199, tick_clk, setN_clk] at c1 c3
    have yB : Base n Y := qB.agr cag (by omega) cout
    apply HT.of_wp
    simp only [wp]
    refine ⟨by omega, by omega, ?_⟩
    have hcard : (S1 (n := n) bS).card ≤ n := by simpa using Finset.card_le_univ (S1 (n := n) bS)
    refine ⟨yB.setN (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA' hA i
      rw [arr_tick, arr_setN_var _ (by omega), cag.arr (by omega), arr_tick,
        arr_setN_var _ (by omega), pag.arr (by omega), arr_tick, iA A hA' hA]
    · intro v
      rw [arr_tick, arr_setN_var _ (by omega), cag.arr (by omega), arr_tick,
        arr_setN_var _ (by omega), pag.arr (by omega), arr_tick, i4 v]
    · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]
      rw [cag 1 (by omega)]; simp only [setN_nat, tick_nat, reduceIte]; exact p1
    · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]
      rw [cag 192 (by omega)]; simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]
      rw [pag 192 (by omega)]; exact i3
    · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; exact S2_CT G c1
    · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; exact c2
    · simp only [tick_clk, setN_clk]
      have := rec1_cost n
      have : n / 2 * (3 * n + 10) ≤ n * (3 * n + 10) := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      generalize n / 2 * (3 * n + 10) = P at *
      generalize n * (3 * n + 10) = Q at *
      generalize n * (3 * n + 9) = R at *
      generalize n * (3 * n + 16 + n * (9 * n + 20)) = U at *
      omega
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
def TBODY : Stmt :=
  .seq (.ncopy 129 105) (.seq LB (.seq (PW 118 110) (.seq (.nsub 120 105 118) (.seq (.nget 121 5 120)
    (.seq (.nadd 122 101 110) (.seq RN (.seq (.nget 123 5 130) (.seq (.naddi 123 123 1)
      (.ite (.nle 121 123) (.nset 5 105 123) (.nset 5 105 121))))))))))
def TAB : Stmt := forUp 105 104 (.ite (.nlt 100 105) TBODY .skip)
theorem tab_cost (n : ℕ) : n * (3 * n + 11) + n * (9 * n + 20) + 3 * n + 27 ≤ 40 * (n + 1) ^ 2 := by
  ring_nf; omega
set_option maxHeartbeats 2000000 in
theorem TAB_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (σ : HState)
    (hB : Base n σ) (hZ : ∀ A < 64, ∀ i, σ.arr A i = 0) :
    HT (ctxOf G w) (fun τ => τ = σ) TAB (fun τ => Base n τ ∧
      (∀ t < 2 ^ (n - n / 2), τ.arr 5 t = mis G (S2 (n := n) t)) ∧
      (∀ A < 64, A ≠ 5 → ∀ i, τ.arr A i = 0) ∧
      τ.clk ≤ σ.clk + 2 + 2 ^ (n - n / 2) * (40 * (n + 1) ^ 2)) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hP : 2 ^ (n - n / 2) ≤ Mb n := Mb_pow (by omega)
  unfold TAB
  refine (HT.forUp (by omega) (by omega) (2 ^ (n - n / 2))
    (fun t τ => τ.nat 105 = t ∧ Base n τ ∧ (∀ t' < t, τ.arr 5 t' = mis G (S2 (n := n) t')) ∧
      (∀ t', t ≤ t' → τ.arr 5 t' = 0) ∧ (∀ A < 64, A ≠ 5 → ∀ i, τ.arr A i = 0) ∧
      τ.clk ≤ σ.clk + 1 + t * (40 * (n + 1) ^ 2)) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro t τ h; exact ⟨h.1, h.2.1.h104⟩
  · intro t ht τ ⟨i1, iB, i2, i3, i4, i5⟩
    have fin : ∀ Z : HState, Z.nat 105 = t → Base n Z →
        (∀ j, Z.arr 5 j = if j = t then mis G (S2 (n := n) t) else τ.arr 5 j) →
        (∀ A < 64, A ≠ 5 → ∀ j, Z.arr A j = τ.arr A j) →
        Z.clk ≤ τ.clk + 26 + n * (3 * n + 11) + 3 * n + n * (9 * n + 20) →
        (Z.nat 105 = t ∧ t + 1 ≤ (ctxOf G w).M ∧
          ((Z.setN 105 (t + 1)).tick.nat 105 = t + 1 ∧ Base n (Z.setN 105 (t + 1)).tick ∧
          (∀ t' < t + 1, (Z.setN 105 (t + 1)).tick.arr 5 t' = mis G (S2 (n := n) t')) ∧
          (∀ t', t + 1 ≤ t' → (Z.setN 105 (t + 1)).tick.arr 5 t' = 0) ∧
          (∀ A < 64, A ≠ 5 → ∀ i, (Z.setN 105 (t + 1)).tick.arr A i = 0) ∧
          (Z.setN 105 (t + 1)).tick.clk ≤ σ.clk + 1 + (t + 1) * (40 * (n + 1) ^ 2))) := by
      intro Z z1 zB z2 z3 z4
      refine ⟨z1, by rw [hM]; omega, by simp, zB.setN (by omega), ?_, ?_, ?_, ?_⟩
      · intro t' ht'
        rw [arr_tick, arr_setN_var _ (by omega), z2]
        split_ifs with h
        · rw [h]
        · exact i2 t' (by omega)
      · intro t' ht'
        rw [arr_tick, arr_setN_var _ (by omega), z2, if_neg (by omega)]
        exact i3 t' (by omega)
      · intro A hA hA5 i
        rw [arr_tick, arr_setN_var _ (by omega), z3 A hA hA5]; exact i4 A hA hA5 i
      · simp only [tick_clk, setN_clk]
        have := tab_cost n
        rw [add_mul, one_mul]
        generalize t * (40 * (n + 1) ^ 2) = P at *
        generalize n * (3 * n + 11) = Q at *
        generalize n * (9 * n + 20) = R at *
        omega
    have finA : ∀ (W : HState) (v : ℕ), W.nat 105 = t → Base n W → Agr 110 143 τ W →
        v = mis G (S2 (n := n) t) →
        W.clk ≤ τ.clk + 25 + n * (3 * n + 11) + 3 * n + n * (9 * n + 20) →
        ((W.setN (arrAddr 5 (W.nat 105)) v).tick.nat 105 = t ∧ t + 1 ≤ (ctxOf G w).M ∧
          (((W.setN (arrAddr 5 (W.nat 105)) v).tick.setN 105 (t + 1)).tick.nat 105 = t + 1 ∧
          Base n ((W.setN (arrAddr 5 (W.nat 105)) v).tick.setN 105 (t + 1)).tick ∧
          (∀ t' < t + 1, ((W.setN (arrAddr 5 (W.nat 105)) v).tick.setN 105 (t + 1)).tick.arr 5 t' =
            mis G (S2 (n := n) t')) ∧
          (∀ t', t + 1 ≤ t' →
            ((W.setN (arrAddr 5 (W.nat 105)) v).tick.setN 105 (t + 1)).tick.arr 5 t' = 0) ∧
          (∀ A < 64, A ≠ 5 → ∀ i,
            ((W.setN (arrAddr 5 (W.nat 105)) v).tick.setN 105 (t + 1)).tick.arr A i = 0) ∧
          ((W.setN (arrAddr 5 (W.nat 105)) v).tick.setN 105 (t + 1)).tick.clk ≤
            σ.clk + 1 + (t + 1) * (40 * (n + 1) ^ 2))) := by
      intro W v h1 h2 h3 h4 h5
      apply fin
      · simp only [tick_nat, setN_nat]; rw [if_neg (by unfold arrAddr; omega), h1]
      · exact h2.setA
      · intro j
        rw [arr_tick, arr_setN_arr _ (by omega) (by omega), h1]
        by_cases hj : j = t
        · rw [if_pos ⟨rfl, hj⟩, if_pos hj, h4]
        · rw [if_neg (fun h => hj h.2), if_neg hj, h3.arr (by omega)]
      · intro A hA hA5 j
        rw [arr_tick, arr_setN_arr _ (by omega) (by omega), if_neg (fun h => hA5 h.1),
          h3.arr (by omega)]
      · simp only [tick_clk, setN_clk]; omega
    apply HT.ite' (by simp only [Cond.wf]; omega)
    · intro hpos
      simp only [Cond.eval, tick_nat, iB.h100, i1] at hpos
      have htb : t < 2 ^ (n - n / 2) := ht
      unfold TBODY
      apply HT.wp_seq
      simp only [wp]
      refine ⟨by omega, by omega, ?_⟩
      refine HT.bind (LB_spec _ (by simp [i1]; omega) (by simp [i1, hM]; omega)) ?_
      rintro X2 ⟨⟨l1, l2, l3⟩, lag, lo⟩
      simp only [tick_nat, setN_nat, if_pos, tick_clk, setN_clk] at l1 l2 l3
      norm_num [i1] at l1 l2 l3
      have lag' : Agr 110 143 τ X2 := (Agr.setNt (lo := 110) (hi := 143) _ (by omega)).trans
        (Agr.mono (lo := 110) (hi := 116) lag (by omega) (by omega))
      have hi : n / 2 + X2.nat 110 < n := testBit_hi htb l1
      have x0 : X2.nat 0 = n := by rw [lag' 0 (by omega), iB.h0]
      have x101 : X2.nat 101 = n / 2 := by rw [lag' 101 (by omega), iB.h101]
      have x102 : X2.nat 102 = n - n / 2 := by rw [lag' 102 (by omega), iB.h102]
      have x105 : X2.nat 105 = t := by rw [lag' 105 (by omega), i1]
      refine HT.bind (HT.frameR (InR_PW _ _) (PW_spec 118 110 (by omega) (by omega) (by omega) X2
        (by rw [hM]; exact Mb_pow (by omega)))) ?_
      rintro X3 ⟨⟨p1, p2⟩, pag, po⟩
      have pag' : Agr 110 143 τ X3 := lag'.trans (fun a ha => pag a (by omega))
      have y0 : X3.nat 0 = n := by rw [pag 0 (by omega), x0]
      have y101 : X3.nat 101 = n / 2 := by rw [pag 101 (by omega), x101]
      have y102 : X3.nat 102 = n - n / 2 := by rw [pag 102 (by omega), x102]
      have y105 : X3.nat 105 = t := by rw [pag 105 (by omega), x105]
      have y110 : X3.nat 110 = X2.nat 110 := pag 110 (by omega)
      have y5 : ∀ j, X3.arr 5 j = τ.arr 5 j := fun j => pag'.arr (by omega) 5 j
      set i := X2.nat 110 with hidef
      have hsub : t - 2 ^ i < t := Nat.sub_lt hpos (Nat.two_pow_pos _)
      have hfa : τ.arr 5 (t - 2 ^ i) = mis G (S2 (n := n) (t - 2 ^ i)) := i2 _ hsub
      apply HT.wp_seq
      simp only [wp]
      refine ⟨by omega, by omega, by omega, ?_⟩
      apply HT.wp_seq
      simp only [wp]
      refine ⟨by omega, by omega, by omega, ?_⟩
      apply HT.wp_seq
      simp only [wp]
      refine ⟨by omega, by omega, by omega, by simp [y101, y110, hM]; omega, ?_⟩
      refine HT.bind (RN_spec G w _ (by simp [y0]) (by simp [y101]) (by simp [y102])
        (by simp [y101, y110]; omega) (by simp [y105, p1]; omega)) ?_
      rintro X5 ⟨⟨r1, r2, r3⟩, rag, ro⟩
      simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, tick_clk, setN_clk, y105, p1, y101, y110] at r1 r2 r3
      have rag' : Agr 110 143 τ X5 := pag'.trans
        ((((Agr.setNt (lo := 110) (hi := 143) _ (by omega)).trans
          (Agr.setNt (lo := 110) (hi := 143) _ (by omega))).trans
          (Agr.setNt (lo := 110) (hi := 143) _ (by omega))).trans (rag.mono (by omega) (by omega)))
      have w105 : X5.nat 105 = t := by rw [rag' 105 (by omega), i1]
      have w121 : X5.nat 121 = mis G (S2 (n := n) (t - 2 ^ i)) := by
        rw [rag 121 (by omega)]; simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, y105, p1]
        rw [arr_tick, arr_setN_var _ (by omega), y5, hfa]
      have w5 : ∀ j, X5.arr 5 j = τ.arr 5 j := fun j => rag'.arr (by omega) 5 j
      have hres := S2_RN G hi r1
      have hres' : S2 (n := n) (X5.nat 130) =
          (S2 (n := n) (t - 2 ^ i)).filter (fun u => ¬ G.Adj ⟨n / 2 + i, hi⟩ u) := hres
      have hrec := tab_step G l1 hi hres'
      have hb : X5.arr 5 (X5.nat 130) = mis G (S2 (n := n) (X5.nat 130)) := by
        rw [w5]; exact i2 _ (by omega)
      have hmn1 := mis_le_n G (S2 (n := n) (X5.nat 130))
      have hmn2 := mis_le_n G (S2 (n := n) (t - 2 ^ i))
      have hBX : Base n X5 := iB.agr rag' (by omega) (by rw [ro]; simp only [tick_out, setN_out]; rw [po, lo]; simp)
      have hclk5 : X5.clk ≤ τ.clk + 22 + i * (3 * i + 11) + 3 * i + (n - n / 2) * (9 * n + 20) := by
        rw [p2] at r3; omega
      have hii : i * (3 * i + 11) ≤ n * (3 * n + 11) := Nat.mul_le_mul (by omega) (by omega)
      have hnb : (n - n / 2) * (9 * n + 20) ≤ n * (9 * n + 20) := Nat.mul_le_mul (by omega) le_rfl
      apply HT.of_wp
      simp only [wp]
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by simp only [Cond.wf]; omega,
        ?_, ?_⟩
      · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [hb, hM]; omega
      · intro hle
        simp only [Cond.eval, setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff] at hle
        rw [hb, w121] at hle
        refine ⟨by omega, by omega, by omega, ?_⟩
        apply finA
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, w105]
        · exact ((hBX.setN (by omega)).setN (by omega)).tick
        · exact (rag'.trans (Agr.setNt _ (by omega))).trans (Agr.setNt _ (by omega))
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [hb, hrec]; omega
        · simp only [tick_clk, setN_clk]; omega
      · intro hle
        simp only [Cond.eval, setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff] at hle
        rw [hb, w121] at hle
        refine ⟨by omega, by omega, by omega, ?_⟩
        apply finA
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff, w105]
        · exact ((hBX.setN (by omega)).setN (by omega)).tick
        · exact (rag'.trans (Agr.setNt _ (by omega))).trans (Agr.setNt _ (by omega))
        · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [w121, hrec]; omega
        · simp only [tick_clk, setN_clk]; omega
    · intro hpos
      simp only [Cond.eval, tick_nat, iB.h100, i1] at hpos
      have ht0 : t = 0 := by omega
      subst ht0
      apply HT.rfl_of
      apply fin
      · simp [i1]
      · exact iB.tick.tick
      · intro j
        simp only [arr_tick]
        split_ifs with h
        · rw [h, i3 0 le_rfl, S2_zero, mis_empty]
        · rfl
      · intro A hA hA5 j; rfl
      · simp only [tick_clk]; omega
  · refine ⟨by simp, hB.setN (by omega), fun t' h => absurd h (by omega), ?_, ?_, by simp⟩
    · intro t' _; rw [arr_tick, arr_setN_var _ (by omega)]; exact hZ 5 (by omega) t'
    · intro A hA _ i; rw [arr_tick, arr_setN_var _ (by omega)]; exact hZ A hA i
  · rintro σ' ⟨τ, ⟨i1, iB, i2, i3, i4, i5⟩, rfl⟩
    exact ⟨iB.tick, fun t ht => i2 t ht, fun A hA hA5 i => i4 A hA hA5 i, by simp only [tick_clk]; omega⟩
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
section steps
variable {ctx : Ctx}
theorem HT.nadd_s {σ₀ : HState} {x y z : ℕ} {t : Stmt} {R : HState → Prop}
    (hx : x < 1000) (hy : y < 1000) (hz : z < 1000) (hb : σ₀.nat y + σ₀.nat z ≤ ctx.M)
    (k : ∀ τ : HState, τ.nat x = σ₀.nat y + σ₀.nat z → (∀ a, a ≠ x → τ.nat a = σ₀.nat a) →
      τ.out = σ₀.out → τ.clk = σ₀.clk + 1 → HT ctx (fun σ => σ = τ) t R) :
    HT ctx (fun σ => σ = σ₀) (.seq (.nadd x y z) t) R :=
  HT.bind (HT.of_wp (Q := fun σ => σ = (σ₀.setN x (σ₀.nat y + σ₀.nat z)).tick)
    ⟨hx, hy, hz, hb, rfl⟩) (fun τ h => h ▸ k _ (by simp) (fun a ha => by simp [ha]) rfl rfl)
theorem HT.naddi_s {σ₀ : HState} {x y c : ℕ} {t : Stmt} {R : HState → Prop}
    (hx : x < 1000) (hy : y < 1000) (hb : σ₀.nat y + c ≤ ctx.M)
    (k : ∀ τ : HState, τ.nat x = σ₀.nat y + c → (∀ a, a ≠ x → τ.nat a = σ₀.nat a) →
      τ.out = σ₀.out → τ.clk = σ₀.clk + 1 → HT ctx (fun σ => σ = τ) t R) :
    HT ctx (fun σ => σ = σ₀) (.seq (.naddi x y c) t) R :=
  HT.bind (HT.of_wp (Q := fun σ => σ = (σ₀.setN x (σ₀.nat y + c)).tick)
    ⟨hx, hy, hb, rfl⟩) (fun τ h => h ▸ k _ (by simp) (fun a ha => by simp [ha]) rfl rfl)
theorem HT.nset_s {σ₀ : HState} {A i y : ℕ} {t : Stmt} {R : HState → Prop}
    (hA : A < 64) (hi : i < 1000) (hy : y < 1000)
    (k : ∀ τ : HState, (∀ A' < 64, ∀ j, τ.arr A' j =
        if A' = A ∧ j = σ₀.nat i then σ₀.nat y else σ₀.arr A' j) →
      (∀ a < 1024, τ.nat a = σ₀.nat a) →
      τ.out = σ₀.out → τ.clk = σ₀.clk + 1 → HT ctx (fun σ => σ = τ) t R) :
    HT ctx (fun σ => σ = σ₀) (.seq (.nset A i y) t) R :=
  HT.bind (HT.of_wp (Q := fun σ => σ = (σ₀.setN (arrAddr A (σ₀.nat i)) (σ₀.nat y)).tick)
    ⟨hA, hi, hy, rfl⟩) (fun τ h => h ▸ k _
      (fun A' hA' j => by rw [arr_tick, arr_setN_arr _ hA hA'])
      (fun a ha => by simp only [tick_nat, setN_nat]; rw [if_neg (by unfold arrAddr; omega)])
      rfl rfl)
theorem HT.nsub_s {σ₀ : HState} {x y z : ℕ} {t : Stmt} {R : HState → Prop}
    (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
    (k : ∀ τ : HState, τ.nat x = σ₀.nat y - σ₀.nat z → (∀ a, a ≠ x → τ.nat a = σ₀.nat a) →
      τ.out = σ₀.out → τ.clk = σ₀.clk + 1 → HT ctx (fun σ => σ = τ) t R) :
    HT ctx (fun σ => σ = σ₀) (.seq (.nsub x y z) t) R :=
  HT.bind (HT.of_wp (Q := fun σ => σ = (σ₀.setN x (σ₀.nat y - σ₀.nat z)).tick)
    ⟨hx, hy, hz, rfl⟩) (fun τ h => h ▸ k _ (by simp) (fun a ha => by simp [ha]) rfl rfl)
theorem HT.nget_s {σ₀ : HState} {x A i : ℕ} {t : Stmt} {R : HState → Prop}
    (hx : x < 1000) (hA : A < 64) (hi : i < 1000)
    (k : ∀ τ : HState, τ.nat x = σ₀.arr A (σ₀.nat i) → (∀ a, a ≠ x → τ.nat a = σ₀.nat a) →
      τ.out = σ₀.out → τ.clk = σ₀.clk + 1 → HT ctx (fun σ => σ = τ) t R) :
    HT ctx (fun σ => σ = σ₀) (.seq (.nget x A i) t) R :=
  HT.bind (HT.of_wp (Q := fun σ => σ = (σ₀.setN x (σ₀.arr A (σ₀.nat i))).tick)
    ⟨hx, hA, hi, rfl⟩) (fun τ h => h ▸ k _ (by simp) (fun a ha => by simp [ha]) rfl rfl)
end steps
theorem HT.ncopy_s {ctx : Ctx} {σ₀ : HState} {x y : ℕ} {t : Stmt} {R : HState → Prop}
    (hx : x < 1000) (hy : y < 1000)
    (k : ∀ τ : HState, τ.nat x = σ₀.nat y → (∀ a, a ≠ x → τ.nat a = σ₀.nat a) →
      τ.out = σ₀.out → τ.clk = σ₀.clk + 1 → HT ctx (fun σ => σ = τ) t R) :
    HT ctx (fun σ => σ = σ₀) (.seq (.ncopy x y) t) R :=
  HT.bind (HT.of_wp (Q := fun σ => σ = (σ₀.setN x (σ₀.nat y)).tick)
    ⟨hx, hy, rfl⟩) (fun τ h => h ▸ k _ (by simp) (fun a ha => by simp [ha]) rfl rfl)
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
def RBODY : Stmt :=
  .seq LB (.seq (PW 118 110) (.seq (.nsub 120 129 118) (.seq (.nget 121 5 129) (.seq (.nget 123 5 120)
    (.ite (.nle 121 123) (.ncopy 129 120)
      (.seq (.nadd 122 101 110) (.seq (.nset 1 122 109) (.seq (.naddi 1 1 1)
        (.seq RN (.ncopy 129 130))))))))))
def REC2 : Stmt := .loop (.nlt 100 129) RBODY
theorem S2_card_le {n : ℕ} (t : ℕ) : (S2 (n := n) t).card ≤ n := by
  simpa using Finset.card_le_univ (S2 (n := n) t)
theorem low_iff {n bS v : ℕ} :
    (v < n / 2 ∧ bS.testBit v = true) ↔ ∃ u ∈ S1 (n := n) bS, u.val = v := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨v, by omega⟩, mem_S1.2 ⟨h1, h2⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact mem_S1.1 hu
def RELSE : Stmt :=
  .seq (.nadd 122 101 110) (.seq (.nset 1 122 109) (.seq (.naddi 1 1 1) (.seq RN (.ncopy 129 130))))
def RInv {n : ℕ} (G : SimpleGraph (Fin n)) (σ : HState) (bS : ℕ) (τ : HState) : Prop :=
  Base n τ ∧ (∀ A < 64, A ≠ 1 → ∀ i, τ.arr A i = σ.arr A i) ∧
    τ.nat 129 < 2 ^ (n - n / 2) ∧ ∃ R2 : Finset (Fin n), RecInv G bS (τ.nat 129) R2 ∧
      (∀ v, τ.arr 1 v = if (v < n / 2 ∧ bS.testBit v) ∨ (∃ u ∈ R2, u.val = v) then 1 else 0) ∧
      τ.nat 1 = (S1 (n := n) bS).card + R2.card ∧
      τ.clk + (S2 (n := n) (τ.nat 129)).card * (40 * (n + 1) ^ 2) ≤
        σ.clk + (S2 (n := n) (σ.nat 129)).card * (40 * (n + 1) ^ 2)
set_option maxHeartbeats 2000000 in
theorem rec_else {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (σ : HState) (bS : ℕ)
    (hI : Independent G (S1 (n := n) bS))
    (τ : HState) (iA : ∀ A < 64, A ≠ 1 → ∀ i, τ.arr A i = σ.arr A i)
    (iT : τ.nat 129 < 2 ^ (n - n / 2)) (R2 : Finset (Fin n))
    (iR : RecInv G bS (τ.nat 129) R2)
    (i1 : ∀ v, τ.arr 1 v = if (v < n / 2 ∧ bS.testBit v) ∨ (∃ u ∈ R2, u.val = v) then 1 else 0)
    (ik : τ.nat 1 = (S1 (n := n) bS).card + R2.card)
    (ic : τ.clk + (S2 (n := n) (τ.nat 129)).card * (40 * (n + 1) ^ 2) ≤
        σ.clk + (S2 (n := n) (σ.nat 129)).card * (40 * (n + 1) ^ 2))
    (i : ℕ) (l1 : (τ.nat 129).testBit i = true) (hi : n / 2 + i < n)
    (hgt : mis G (S2 (n := n) (τ.nat 129 - 2 ^ i)) < mis G (S2 (n := n) (τ.nat 129)))
    (W : HState) (wB : Base n W) (w110 : W.nat 110 = i) (w120 : W.nat 120 = τ.nat 129 - 2 ^ i)
    (w1 : W.nat 1 = τ.nat 1) (wA : ∀ A < 64, ∀ j, W.arr A j = τ.arr A j)
    (wc : W.clk ≤ τ.clk + 17 + i * (3 * i + 11) + 3 * i) :
    HT (ctxOf G w) (fun σ' => σ' = W) RELSE (fun σ' => RInv G σ bS σ' ∧
      (S2 (n := n) (σ'.nat 129)).card < (S2 (n := n) (τ.nat 129)).card) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hii : i * (3 * i + 11) ≤ n * (3 * n + 11) := Nat.mul_le_mul (by omega) (by omega)
  have hcost := tab_cost n
  have hR2n : R2.card ≤ n := by simpa using Finset.card_le_univ R2
  have hRd : (S1 (n := n) bS ∪ R2).card = (S1 (n := n) bS).card + R2.card :=
    Finset.card_union_of_disjoint (disj_S1_avail bS R2 iR.1)
  have hRn : (S1 (n := n) bS).card + R2.card ≤ n := by
    rw [← hRd]; simpa using Finset.card_le_univ (S1 (n := n) bS ∪ R2)
  have hv : (⟨n / 2 + i, hi⟩ : Fin n) ∉ R2 := fun h => Finset.disjoint_left.1 iR.2.2.2.1 h
    (mem_S2_bit l1 hi)
  have hcard_lt : (S2 (n := n) (τ.nat 129 - 2 ^ i)).card < (S2 (n := n) (τ.nat 129)).card :=
    S2_card_lt l1 hi
  have hsub : τ.nat 129 - 2 ^ i < 2 ^ (n - n / 2) := lt_of_le_of_lt (Nat.sub_le _ _) iT
  unfold RELSE
  apply HT.nadd_s (by omega) (by omega) (by omega) (by rw [wB.h101, w110, hM]; omega)
  intro Y1 e1 f1 o1 c1
  rw [wB.h101, w110] at e1
  apply HT.nset_s (by omega) (by omega) (by omega)
  intro Y2 e2 f2 o2 c2
  have y2_1 : Y2.nat 1 = τ.nat 1 := by rw [f2 1 (by omega), f1 1 (by omega), w1]
  apply HT.naddi_s (by omega) (by omega) (by rw [y2_1, ik, hM]; omega)
  intro Y3 e3 f3 o3 c3
  have g : ∀ a, a < 1024 → a ≠ 1 → a ≠ 122 → Y3.nat a = W.nat a := fun a ha h1 h2 => by
    rw [f3 a h1, f2 a ha, f1 a h2]
  have g122 : Y3.nat 122 = n / 2 + i := by rw [f3 122 (by omega), f2 122 (by omega), e1]
  have Y3B : Base n Y3 := wB.of_eq (fun a ha => g a (by omega) (by omega) (by omega))
    (by rw [o3, o2, o1])
  refine HT.bind (RN_spec G w Y3 Y3B.h0 Y3B.h101 Y3B.h102 (by rw [g122]; exact hi)
    (by rw [g 120 (by omega) (by omega) (by omega), w120]; exact hsub)) ?_
  rintro X5 ⟨⟨r1, r2, r3⟩, rag, ro⟩
  rw [g122, g 120 (by omega) (by omega) (by omega), w120] at r1
  rw [g 120 (by omega) (by omega) (by omega), w120] at r2
  have hres := S2_RN G hi r1
  have hR' := RecInv_else G iR l1 hi hI hres hgt
  have hsubres : S2 (n := n) (X5.nat 130) ⊆ S2 (n := n) (τ.nat 129 - 2 ^ i) := by
    rw [hres]; exact Finset.filter_subset _ _
  have hcard' : (S2 (n := n) (X5.nat 130)).card < (S2 (n := n) (τ.nat 129)).card :=
    lt_of_le_of_lt (Finset.card_le_card hsubres) hcard_lt
  have hB5 : Base n X5 := Y3B.agr rag (by omega) ro
  have x1 : X5.nat 1 = τ.nat 1 + 1 := by
    rw [rag 1 (by omega), e3, f2 1 (by omega), f1 1 (by omega), w1]
  have xa : ∀ A < 64, ∀ j, X5.arr A j = (if A = 1 ∧ j = n / 2 + i then 1 else τ.arr A j) := by
    intro A hA j
    rw [rag.arr (by omega)]
    have : Y3.arr A j = Y2.arr A j := by simp only [arr_def]; exact f3 _ (by unfold arrAddr; omega)
    rw [this, e2 A hA j, e1, f1 109 (by omega), wB.h109]
    split_ifs with h
    · rfl
    · simp only [arr_def]; rw [f1 _ (by unfold arrAddr; omega)]; exact wA A hA j
  apply HT.of_wp
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine ⟨⟨hB5.setN (by omega), ?_, ?_, insert ⟨n / 2 + i, hi⟩ R2, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A hA hA1 j
    rw [arr_tick, arr_setN_var _ (by omega), xa A hA, if_neg (fun h => hA1 h.1), iA A hA hA1]
  · simp only [setN_nat, tick_nat, reduceIte]; omega
  · simp only [setN_nat, tick_nat, reduceIte]; exact hR'.1
  · intro v
    rw [arr_tick, arr_setN_var _ (by omega), xa 1 (by omega), i1 v]
    by_cases hvv : v = n / 2 + i
    · subst hvv
      simp only [true_and, if_true]
      rw [if_pos (Or.inr ⟨⟨n / 2 + i, hi⟩, Finset.mem_insert_self _ _, rfl⟩)]
    · rw [if_neg (fun h => hvv h.2)]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro (h | ⟨u, hu, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, rfl⟩
      · rintro (h | ⟨u, hu, rfl⟩)
        · exact Or.inl h
        · rcases Finset.mem_insert.1 hu with rfl | hu
          · exact absurd rfl hvv
          · exact Or.inr ⟨u, hu, rfl⟩
  · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]
    rw [x1, ik, Finset.card_insert_of_notMem hv]; ring
  · simp only [setN_nat, tick_nat, reduceIte, tick_clk, setN_clk]
    have hnb : (n - n / 2) * (9 * n + 20) ≤ n * (9 * n + 20) := Nat.mul_le_mul (by omega) le_rfl
    have hc3 : X5.clk ≤ W.clk + 7 + (n - n / 2) * (9 * n + 20) := by
      rw [c3, c2, c1] at r3; omega
    generalize (S2 (n := n) (X5.nat 130)).card = V' at *
    generalize (S2 (n := n) (τ.nat 129)).card = V at *
    have : V' * (40 * (n + 1) ^ 2) + 40 * (n + 1) ^ 2 ≤ V * (40 * (n + 1) ^ 2) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcard'
    generalize V' * (40 * (n + 1) ^ 2) = A1 at *
    generalize V * (40 * (n + 1) ^ 2) = A2 at *
    generalize i * (3 * i + 11) = Q1 at *
    generalize n * (3 * n + 11) = Q2 at *
    generalize n * (9 * n + 20) = Q3 at *
    generalize (n - n / 2) * (9 * n + 20) = Q4 at *
    omega
  · simp only [setN_nat, tick_nat, reduceIte]; exact hcard'
set_option maxHeartbeats 2000000 in
theorem REC2_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (σ : HState) (bS : ℕ)
    (hB : Base n σ) (hT : ∀ t < 2 ^ (n - n / 2), σ.arr 5 t = mis G (S2 (n := n) t))
    (hI : Independent G (S1 (n := n) bS)) (hval : val G bS = mis G Finset.univ)
    (h1 : ∀ v, σ.arr 1 v = if v < n / 2 ∧ bS.testBit v then 1 else 0)
    (hk : σ.nat 1 = (S1 (n := n) bS).card)
    (hav : S2 (n := n) (σ.nat 129) = avail G bS) (hTc : σ.nat 129 < 2 ^ (n - n / 2)) :
    HT (ctxOf G w) (fun τ => τ = σ) REC2 (fun τ => Base n τ ∧
      (∀ A < 64, A ≠ 1 → ∀ i, τ.arr A i = σ.arr A i) ∧
      ∃ R : Finset (Fin n), IsMIS G R ∧ (∀ v, τ.arr 1 v = if ∃ u ∈ R, u.val = v then 1 else 0) ∧
        τ.nat 1 = R.card ∧ τ.clk ≤ σ.clk + 1 + n * (40 * (n + 1) ^ 2)) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hP : 2 ^ (n - n / 2) ≤ Mb n := Mb_pow (by omega)
  have hS1n : (S1 (n := n) bS).card ≤ n := by simpa using Finset.card_le_univ (S1 (n := n) bS)
  let CR := 40 * (n + 1) ^ 2
  let Inv : HState → Prop := RInv G σ bS
  refine (HT.while' Inv (fun τ => (S2 (n := n) (τ.nat 129)).card) (by simp only [Cond.wf]; omega)
    ?_ ?_).post ?_
  · rintro τ ⟨iB, iA, iT, R2, iR, i1, ik, ic⟩ hc
    simp only [Cond.eval, iB.h100] at hc
    have hR2n : R2.card ≤ n := by simpa using Finset.card_le_univ R2
    have hRd : (S1 (n := n) bS ∪ R2).card = (S1 (n := n) bS).card + R2.card :=
      Finset.card_union_of_disjoint (disj_S1_avail bS R2 iR.1)
    have hRn : (S1 (n := n) bS).card + R2.card ≤ n := by
      rw [← hRd]; simpa using Finset.card_le_univ (S1 (n := n) bS ∪ R2)
    unfold RBODY
    refine HT.bind (LB_spec τ.tick (by simp; omega) (by simp [hM]; omega)) ?_
    rintro X2 ⟨⟨l1, l2, l3⟩, lag, lo⟩
    simp only [tick_nat, tick_clk] at l1 l2 l3
    set i := X2.nat 110 with hidef
    have hi : n / 2 + i < n := testBit_hi iT l1
    have lag' : Agr 110 200 τ X2 := Agr.mono (lo := 110) (hi := 116) lag (by omega) (by omega)
    refine HT.bind (HT.frameR (InR_PW _ _) (PW_spec 118 110 (by omega) (by omega) (by omega) X2
      (by rw [hM]; exact Mb_pow (by omega)))) ?_
    rintro X3 ⟨⟨p1, p2⟩, pag, po⟩
    rw [← hidef] at p1 p2
    have ag3 : Agr 110 200 τ X3 := lag'.trans (fun a ha => pag a (by omega))
    have y129 : X3.nat 129 = τ.nat 129 := by rw [pag 129 (by omega), lag 129 (by omega)]; rfl
    have y110 : X3.nat 110 = i := pag 110 (by omega)
    have yB : Base n X3 := iB.agr ag3 (by omega) (by rw [po, lo]; rfl)
    have y5 : ∀ j, X3.arr 5 j = σ.arr 5 j := fun j => by rw [ag3.arr (by omega), iA 5 (by omega) (by omega)]
    have y1 : ∀ j, X3.arr 1 j = τ.arr 1 j := fun j => ag3.arr (by omega) 1 j
    have hsub : τ.nat 129 - 2 ^ i < 2 ^ (n - n / 2) := by omega
    have fa : X3.arr 5 (τ.nat 129) = mis G (S2 (n := n) (τ.nat 129)) := by rw [y5, hT _ iT]
    have fb : X3.arr 5 (τ.nat 129 - 2 ^ i) = mis G (S2 (n := n) (τ.nat 129 - 2 ^ i)) := by
      rw [y5, hT _ hsub]
    have hcl : X3.clk ≤ τ.clk + 13 + i * (3 * i + 11) + 3 * i := by rw [p2]; omega
    have hii : i * (3 * i + 11) ≤ n * (3 * n + 11) := Nat.mul_le_mul (by omega) (by omega)
    have hcost := tab_cost n
    have hcard_lt : (S2 (n := n) (τ.nat 129 - 2 ^ i)).card < (S2 (n := n) (τ.nat 129)).card :=
      S2_card_lt l1 hi
    apply HT.nsub_s (by omega) (by omega) (by omega)
    intro Y1 e1 f1 o1 c1
    rw [y129, p1] at e1
    apply HT.nget_s (by omega) (by omega) (by omega)
    intro Y2 e2 f2 o2 c2
    have q2 : Y1.arr 5 (Y1.nat 129) = mis G (S2 (n := n) (τ.nat 129)) := by
      simp only [arr_def]; rw [f1 _ (by unfold arrAddr; omega), f1 129 (by omega), ← arr_def, y129, fa]
    rw [q2] at e2
    apply HT.nget_s (by omega) (by omega) (by omega)
    intro Y3 e3 f3 o3 c3
    have q3 : Y2.arr 5 (Y2.nat 120) = mis G (S2 (n := n) (τ.nat 129 - 2 ^ i)) := by
      simp only [arr_def]; rw [f2 _ (by unfold arrAddr; omega), f2 120 (by omega), e1, f1 _ (by unfold arrAddr; omega), ← arr_def, fb]
    rw [q3] at e3
    have g : ∀ a, a ≠ 120 → a ≠ 121 → a ≠ 123 → Y3.nat a = X3.nat a := fun a h1 h2 h3 => by
      rw [f3 a h3, f2 a h2, f1 a h1]
    have z121 : Y3.nat 121 = mis G (S2 (n := n) (τ.nat 129)) := by rw [f3 121 (by omega), e2]
    have z120 : Y3.nat 120 = τ.nat 129 - 2 ^ i := by rw [f3 120 (by omega), f2 120 (by omega), e1]
    have zB : Base n Y3 := yB.of_eq (fun a ha => g a (by omega) (by omega) (by omega))
      (by rw [o3, o2, o1])
    have zA : ∀ A < 64, ∀ j, Y3.arr A j = τ.arr A j := fun A hA j => by
      have := g (arrAddr A j) (by unfold arrAddr; omega) (by unfold arrAddr; omega)
        (by unfold arrAddr; omega)
      simp only [arr_def]; rw [this]; exact ag3.arr (by omega) A j
    have zc : Y3.clk ≤ τ.clk + 16 + i * (3 * i + 11) + 3 * i := by omega
    apply HT.ite' (by simp only [Cond.wf]; omega)
    · intro hle
      simp only [Cond.eval, z121, e3] at hle
      apply HT.of_wp
      simp only [wp]
      refine ⟨by omega, by omega, ?_⟩
      have hR' := RecInv_then G iR l1 hi hle
      have hc' : (S2 (n := n) (τ.nat 129 - 2 ^ i)).card + 1 ≤ (S2 (n := n) (τ.nat 129)).card :=
        hcard_lt
      refine ⟨⟨zB.tick.setN (by omega), ?_, ?_, R2, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro A hA hA1 j
        rw [arr_tick, arr_setN_var _ (by omega), arr_tick, zA A hA, iA A hA hA1]
      · simp only [setN_nat, tick_nat, reduceIte, z120]; exact hsub
      · simp only [setN_nat, tick_nat, reduceIte, z120]; exact hR'
      · intro v
        rw [arr_tick, arr_setN_var _ (by omega), arr_tick, zA 1 (by omega), i1]
      · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]
        rw [g 1 (by omega) (by omega) (by omega), ag3 1 (by omega), ik]
      · simp only [setN_nat, tick_nat, reduceIte, z120, tick_clk, setN_clk]
        generalize (S2 (n := n) (τ.nat 129 - 2 ^ i)).card = V' at *
        generalize (S2 (n := n) (τ.nat 129)).card = V at *
        have : V' * CR + CR ≤ V * CR := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc'
        generalize V' * CR = A1 at *
        generalize V * CR = A2 at *
        generalize i * (3 * i + 11) = Q1 at *
        generalize n * (3 * n + 11) = Q2 at *
        generalize n * (9 * n + 20) = Q3 at *
        omega
      · simp only [setN_nat, tick_nat, reduceIte, z120]; exact hcard_lt
    · intro hgt
      simp only [Cond.eval, z121, e3, not_le] at hgt
      refine (rec_else G w σ bS hI τ iA iT R2 iR i1 ik ic i l1 hi hgt _ zB.tick ?_ z120 ?_ ?_ ?_).post
        (fun σ' h => h)
      · simp only [tick_nat]; rw [g 110 (by omega) (by omega) (by omega), y110]
      · simp only [tick_nat]; rw [g 1 (by omega) (by omega) (by omega), ag3 1 (by omega)]
      · intro A hA j; rw [arr_tick]; exact zA A hA j
      · simp only [tick_clk]; omega
  · refine ⟨hB, fun A _ _ i => rfl, hTc, ∅, RecInv_init G bS _ hI hav, ?_, by simp [hk], le_rfl⟩
    intro v; rw [h1 v]; simp
  · rintro σ' ⟨τ, ⟨iB, iA, iT, R2, iR, i1, ik, ic⟩, hc, rfl⟩
    simp only [Cond.eval, iB.h100, not_lt, Nat.le_zero] at hc
    rw [hc] at iR ic
    obtain ⟨hRI, hRc, -⟩ := RecInv_final G iR hval
    refine ⟨iB.tick, fun A hA hA1 i => iA A hA hA1 i, S1 (n := n) bS ∪ R2, isMIS_of G hRI hRc,
      ?_, ?_, ?_⟩
    · intro v
      rw [arr_tick, i1 v]
      refine if_congr ?_ rfl rfl
      rw [low_iff]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨u, Finset.mem_union_left _ hu, rfl⟩
        · exact ⟨u, Finset.mem_union_right _ hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        rcases Finset.mem_union.1 hu with hu | hu
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩
    · simp only [tick_nat]; rw [ik, Finset.card_union_of_disjoint (disj_S1_avail bS R2 iR.1)]
    · simp only [tick_clk]
      have := S2_card_le (n := n) (σ.nat 129)
      have : (S2 (n := n) (σ.nat 129)).card * (40 * (n + 1) ^ 2) ≤ n * (40 * (n + 1) ^ 2) :=
        Nat.mul_le_mul_right _ this
      simp only [S2_zero, Finset.card_empty, zero_mul, add_zero] at ic
      omega
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
def INIT : Stmt :=
  .seq (.nconst 100 0) (.seq (.nin 0 100) (.seq (.nhalf 101 0) (.seq (.nsub 102 0 101)
    (.seq (PW 118 101) (.seq (.ncopy 103 118) (.seq (PW 118 102) (.seq (.ncopy 104 118)
      (.nconst 109 1))))))))
theorem graphInput_n {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) :
    (graphInput G w).naturals.getD 0 0 = n := by
  simp [graphInput]
theorem HT.gen {ctx : Ctx} {σ₀ : HState} {s : Stmt} {Q : HState → Prop}
    (h : ∀ τ, τ = σ₀ → HT ctx (fun σ => σ = τ) s Q) : HT ctx (fun σ => σ = σ₀) s Q := h σ₀ rfl
theorem INIT_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) :
    HT (ctxOf G w) (fun τ => τ = HState.init) INIT (fun τ => Base n τ ∧
      (∀ A < 64, ∀ i, τ.arr A i = 0) ∧ τ.clk ≤ 3 * n + 13) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hI : (ctxOf G w).I = graphInput G w := rfl
  unfold INIT
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [setN_nat, tick_nat, reduceIte]; rw [hI, graphInput_n, hM]; omega
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply HT.gen
  intro S hS
  have s0 : S.nat 0 = n := by
    rw [hS]; simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [hI, graphInput_n]
  have s100 : S.nat 100 = 0 := by rw [hS]; simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]
  have s101 : S.nat 101 = n / 2 := by
    rw [hS]; simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [hI, graphInput_n]
  have s102 : S.nat 102 = n - n / 2 := by
    rw [hS]; simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [hI, graphInput_n]
  have sz : ∀ a, a ≠ 0 → a ≠ 100 → a ≠ 101 → a ≠ 102 → S.nat a = 0 := by
    intro a h1 h2 h3 h4; rw [hS]; simp only [setN_nat, tick_nat]
    rw [if_neg h4, if_neg h3, if_neg h1, if_neg h2]; rfl
  have so : S.out = [] := by rw [hS]; rfl
  have sc : S.clk = 4 := by rw [hS]; rfl
  clear hS
  refine HT.bind (HT.frameR (InR_PW _ _) (PW_spec 118 101 (by omega) (by omega) (by omega) S
    (by rw [s101, hM]; exact Mb_pow (by omega)))) ?_
  rintro X1 ⟨⟨a1, a2⟩, f1, o1⟩
  rw [s101] at a1 a2
  apply HT.ncopy_s (by omega) (by omega)
  intro Y1 e1 g1 p1 c1
  refine HT.bind (HT.frameR (InR_PW _ _) (PW_spec 118 102 (by omega) (by omega) (by omega) Y1
    (by rw [g1 102 (by omega), f1 102 (by omega), s102, hM]; exact Mb_pow (by omega)))) ?_
  rintro X2 ⟨⟨b1, b2⟩, f2, o2⟩
  rw [g1 102 (by omega), f1 102 (by omega), s102] at b1 b2
  apply HT.ncopy_s (by omega) (by omega)
  intro Y2 e2 g2 p2 c2
  apply HT.of_wp
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  have key : ∀ a, (a < 118 ∨ 120 ≤ a) → a ≠ 103 → a ≠ 104 → Y2.nat a = S.nat a := by
    intro a ha h3 h4
    rw [g2 a h4, f2 a ha, g1 a h3, f1 a ha]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [key 0 (by omega) (by omega) (by omega), s0]
  · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [key 101 (by omega) (by omega) (by omega), s101]
  · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [key 102 (by omega) (by omega) (by omega), s102]
  · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]
    rw [g2 103 (by omega), f2 103 (by omega), e1, a1]
  · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [e2, b1]
  · simp only [setN_nat, tick_nat, reduceIte, Nat.reduceEqDiff]; rw [key 100 (by omega) (by omega) (by omega), s100]
  · simp
  · simp only [tick_out, setN_out]; rw [p2, o2, p1, o1, so]
  · intro A hA i
    rw [arr_tick, arr_setN_var _ (by omega)]
    have := key (arrAddr A i) (Or.inr (by unfold arrAddr; omega)) (by unfold arrAddr; omega)
      (by unfold arrAddr; omega)
    simp only [arr_def]; rw [this, sz _ (by unfold arrAddr; omega) (by unfold arrAddr; omega)
      (by unfold arrAddr; omega) (by unfold arrAddr; omega)]
  · simp only [tick_clk, setN_clk]
    have : n / 2 ≤ n := Nat.div_le_self _ _
    omega
def INITTAB : Stmt := .seq INIT TAB
end PTSP.P1
namespace PTSP
open ProportionalTSP.Exact PTSP.P1
open scoped Classical
def phase1 : Stmt := .seq P1.INIT (.seq P1.TAB (.seq P1.SCAN (.seq P1.REC1 P1.REC2)))
theorem phase1_cost (n : ℕ) :
    3 * n + 13 + 2 + 2 ^ ((n + 1) / 2) * (40 * (n + 1) ^ 2) + 4 + 2 ^ ((n + 1) / 2) * (60 * (n + 1) ^ 3)
      + 60 * (n + 1) ^ 3 + 1 + n * (40 * (n + 1) ^ 2) ≤ pf n * 2 ^ ((n + 1) / 2) := by
  unfold pf
  have h1 : 1 ≤ 2 ^ ((n + 1) / 2) := Nat.one_le_two_pow
  have h2 : (n + 1) ^ 3 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  generalize 2 ^ ((n + 1) / 2) = P at *
  generalize (n + 1) ^ 12 = A at *
  have : n * (40 * (n + 1) ^ 2) ≤ 40 * (n + 1) ^ 3 := by
    rw [pow_succ]; nlinarith
  generalize (n + 1) ^ 3 = B at *
  generalize (n + 1) ^ 2 = C at *
  have : P * (40 * C) ≤ P * (40 * B) := Nat.mul_le_mul_left _ (by omega)
  have : P * (60 * B) + P * (40 * B) + 200 * B ≤ 2 ^ 30 * A * P := by
    have : 200 * B ≤ 200 * B * P := Nat.le_mul_of_pos_right _ h1
    nlinarith
  omega
theorem phase1_pf : Phase1Spec phase1 := by
  intro n G w
  refine HT.of_forall (fun σ₀ h₀ => ?_)
  subst h₀
  unfold phase1
  refine HT.bind (INIT_spec G w) ?_
  rintro σA ⟨hA, zA, cA⟩
  refine HT.bind (TAB_spec G w σA hA zA) ?_
  rintro σB ⟨hB, tB, zB, cB⟩
  refine HT.bind (SCAN_spec G w σB hB tB) ?_
  rintro σC ⟨hC, aC, bC, iC, vC, cC⟩
  refine HT.bind (REC1_spec G w σC hC bC (fun v => by rw [aC]; exact zB 1 (by omega) (by omega) v)) ?_
  rintro σD ⟨hD, aD, rD, kD, sD, avD, tD, cD⟩
  rw [sD] at *
  refine (REC2_spec G w σD (σC.nat 192) hD (fun t ht => by
      rw [aD 5 (by omega) (by omega), aC]; exact tB t ht) iC vC rD kD avD tD).post ?_
  rintro τ ⟨hE, aE, R, hR, rE, kE, cE⟩
  have hrs : rSet (n := n) τ = R := by
    ext u
    simp only [rSet, Finset.mem_filter, Finset.mem_univ, true_and, rE u.val]
    constructor
    · intro h
      by_contra hu
      rw [if_neg (fun ⟨u', hu', e⟩ => hu (Fin.ext e ▸ hu'))] at h
      exact absurd h (by norm_num)
    · intro hu; rw [if_pos ⟨u, hu, rfl⟩]
  refine ⟨⟨hE.h0, hE.hout, ?_, ?_, hrs ▸ hR, by rw [hrs, kE], ?_⟩, ?_⟩
  · intro v; rw [rE v]; split_ifs <;> omega
  · intro v hv; rw [rE v, if_neg]; rintro ⟨u, -, rfl⟩; exact absurd u.2 (by omega)
  · intro A hA hA'
    intro i
    have hA1 : A ≠ 1 := by omega
    rw [aE A hA hA1, aD A hA hA1, aC]
    exact zB A hA (by omega) i
  · have := phase1_cost n
    have e : n - n / 2 = (n + 1) / 2 := by omega
    have h2 : 2 ^ (n / 2) ≤ 2 ^ ((n + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (n / 2) * (60 * (n + 1) ^ 3) ≤ 2 ^ ((n + 1) / 2) * (60 * (n + 1) ^ 3) :=
      Nat.mul_le_mul_right _ h2
    rw [e] at cB
    omega
end PTSP

end
section
namespace PTSP.P2
open ProportionalTSP.Exact PTSP PTSP.P1
open scoped Classical
def BODY2 : Stmt :=
  .seq (.nget 205 1 204) (.ite (.nlt 200 205)
    (.seq (.nset 2 201 204) (.seq (.nset 4 204 201) (.naddi 201 201 1)))
    (.seq (.nset 3 202 204) (.seq (.nset 4 204 202) (.naddi 202 202 1))))
def EMIT2 : Stmt := .seq (.emit 1) (forUp 206 1 (.seq (.nget 207 2 206) (.emit 207)))
theorem finRange_map_val {α : Type} (k : ℕ) (g : ℕ → α) :
    (List.finRange k).map (fun r : Fin k => g r.val) = (List.range k).map g := by
  apply List.ext_getElem <;> simp
noncomputable def cR (σ₀ : HState) (v : ℕ) : ℕ := ((Finset.range v).filter (fun u => σ₀.arr 1 u = 1)).card
noncomputable def cL (σ₀ : HState) (v : ℕ) : ℕ := ((Finset.range v).filter (fun u => ¬ σ₀.arr 1 u = 1)).card
theorem cR_zero (σ₀ : HState) : cR σ₀ 0 = 0 := by
  simp only [cR, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
theorem cL_zero (σ₀ : HState) : cL σ₀ 0 = 0 := by
  simp only [cL, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
theorem cR_succ (σ₀ : HState) (v : ℕ) :
    cR σ₀ (v + 1) = cR σ₀ v + (if σ₀.arr 1 v = 1 then 1 else 0) := by
  unfold cR; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => by rw [Finset.mem_filter, Finset.mem_range] at h'; omega)]
  · simp
theorem cL_succ (σ₀ : HState) (v : ℕ) :
    cL σ₀ (v + 1) = cL σ₀ v + (if σ₀.arr 1 v = 1 then 0 else 1) := by
  unfold cL; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h h'
  · simp
  · rw [Finset.card_insert_of_notMem (fun h' => by rw [Finset.mem_filter, Finset.mem_range] at h'; omega)]
theorem cR_le (σ₀ : HState) (v : ℕ) : cR σ₀ v ≤ v := by
  unfold cR; exact (Finset.card_filter_le _ _).trans (by simp)
theorem cL_le (σ₀ : HState) (v : ℕ) : cL σ₀ v ≤ v := by
  unfold cL; exact (Finset.card_filter_le _ _).trans (by simp)
theorem cR_add_cL (σ₀ : HState) (v : ℕ) : cR σ₀ v + cL σ₀ v = v := by
  unfold cR cL; rw [Finset.card_filter_add_card_filter_not]; simp
theorem cR_n {n : ℕ} (σ₀ : HState) : cR σ₀ n = (rSet (n := n) σ₀).card := by
  unfold cR rSet
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨u, h1⟩, h2, rfl⟩
  · rintro ⟨v, h, rfl⟩; exact ⟨v.2, h⟩
def J2 {n : ℕ} (σ₀ : HState) (v : ℕ) (τ : HState) : Prop :=
  τ.nat 204 = v ∧ τ.nat 0 = n ∧ τ.nat 1 = σ₀.nat 1 ∧ τ.nat 2 = n - σ₀.nat 1 ∧ τ.nat 200 = 0 ∧
  τ.out = σ₀.out ∧ (∀ u, τ.arr 1 u = σ₀.arr 1 u) ∧ (∀ A < 64, 10 ≤ A → ∀ i, τ.arr A i = σ₀.arr A i) ∧
  τ.nat 201 = cR σ₀ v ∧ τ.nat 202 = cL σ₀ v ∧
  (∀ c < cR σ₀ v, τ.arr 2 c < v ∧ σ₀.arr 1 (τ.arr 2 c) = 1 ∧ τ.arr 4 (τ.arr 2 c) = c) ∧
  (∀ c < cL σ₀ v, τ.arr 3 c < v ∧ ¬ σ₀.arr 1 (τ.arr 3 c) = 1 ∧ τ.arr 4 (τ.arr 3 c) = c) ∧
  (∀ u < v, (σ₀.arr 1 u = 1 → τ.arr 4 u < cR σ₀ v ∧ τ.arr 2 (τ.arr 4 u) = u) ∧
    (¬ σ₀.arr 1 u = 1 → τ.arr 4 u < cL σ₀ v ∧ τ.arr 3 (τ.arr 4 u) = u)) ∧
  τ.clk ≤ σ₀.clk + 5 + v * 8
theorem J2_stepR {n : ℕ} (σ₀ τ F : HState) (v : ℕ) (hJ : J2 (n := n) σ₀ v τ)
    (hin : σ₀.arr 1 v = 1)
    (h204 : F.nat 204 = v + 1) (h0 : F.nat 0 = τ.nat 0) (h1 : F.nat 1 = τ.nat 1)
    (h2 : F.nat 2 = τ.nat 2) (h200 : F.nat 200 = τ.nat 200) (hout : F.out = τ.out)
    (ha2 : ∀ j, F.arr 2 j = if j = cR σ₀ v then v else τ.arr 2 j)
    (ha3 : ∀ j, F.arr 3 j = τ.arr 3 j)
    (ha4 : ∀ j, F.arr 4 j = if j = v then cR σ₀ v else τ.arr 4 j)
    (haO : ∀ A < 64, A ≠ 2 → A ≠ 3 → A ≠ 4 → ∀ j, F.arr A j = τ.arr A j)
    (h201 : F.nat 201 = cR σ₀ v + 1) (h202 : F.nat 202 = τ.nat 202)
    (hclk : F.clk ≤ τ.clk + 8) : J2 (n := n) σ₀ (v + 1) F := by
  obtain ⟨i1, i0, ik, im, iz, io, i1a, iA, iR, iL, hRl, hLl, hpos, ic⟩ := hJ
  have eR : cR σ₀ (v + 1) = cR σ₀ v + 1 := by rw [cR_succ, if_pos hin]
  have eL : cL σ₀ (v + 1) = cL σ₀ v := by rw [cL_succ, if_pos hin]; rfl
  refine ⟨h204, h0.trans i0, h1.trans ik, h2.trans im, h200.trans iz, hout.trans io,
    fun u => (haO 1 (by omega) (by omega) (by omega) (by omega) u).trans (i1a u),
    fun A hA hA' i => (haO A hA (by omega) (by omega) (by omega) i).trans (iA A hA hA' i),
    by rw [h201, eR], by rw [h202, iL, eL], ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [eR] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · have := hRl c hc
      rw [ha2, if_neg (by omega), ha4, if_neg (by omega)]
      exact ⟨by omega, this.2.1, this.2.2⟩
    · rw [ha2, if_pos rfl, ha4, if_pos rfl]; exact ⟨by omega, hin, rfl⟩
  · intro c hc
    rw [eL] at hc
    have := hLl c hc
    rw [ha3, ha4, if_neg (by omega)]
    exact ⟨by omega, this.2.1, this.2.2⟩
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    · obtain ⟨hp1, hp2⟩ := hpos u hu
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := hp1 h
        rw [ha4, if_neg (by omega), eR, ha2, if_neg (by omega)]
        exact ⟨by omega, b⟩
      · obtain ⟨a, b⟩ := hp2 h
        rw [ha4, if_neg (by omega), eL, ha3]
        exact ⟨a, b⟩
    · refine ⟨fun _ => ?_, fun h => absurd hin h⟩
      rw [ha4, if_pos rfl, eR, ha2, if_pos rfl]; exact ⟨by omega, rfl⟩
  · rw [add_mul, one_mul]; omega
theorem J2_stepL {n : ℕ} (σ₀ τ F : HState) (v : ℕ) (hJ : J2 (n := n) σ₀ v τ)
    (hin : ¬ σ₀.arr 1 v = 1)
    (h204 : F.nat 204 = v + 1) (h0 : F.nat 0 = τ.nat 0) (h1 : F.nat 1 = τ.nat 1)
    (h2 : F.nat 2 = τ.nat 2) (h200 : F.nat 200 = τ.nat 200) (hout : F.out = τ.out)
    (ha2 : ∀ j, F.arr 2 j = τ.arr 2 j)
    (ha3 : ∀ j, F.arr 3 j = if j = cL σ₀ v then v else τ.arr 3 j)
    (ha4 : ∀ j, F.arr 4 j = if j = v then cL σ₀ v else τ.arr 4 j)
    (haO : ∀ A < 64, A ≠ 2 → A ≠ 3 → A ≠ 4 → ∀ j, F.arr A j = τ.arr A j)
    (h201 : F.nat 201 = τ.nat 201) (h202 : F.nat 202 = cL σ₀ v + 1)
    (hclk : F.clk ≤ τ.clk + 8) : J2 (n := n) σ₀ (v + 1) F := by
  obtain ⟨i1, i0, ik, im, iz, io, i1a, iA, iR, iL, hRl, hLl, hpos, ic⟩ := hJ
  have eR : cR σ₀ (v + 1) = cR σ₀ v := by rw [cR_succ, if_neg hin]; rfl
  have eL : cL σ₀ (v + 1) = cL σ₀ v + 1 := by rw [cL_succ, if_neg hin]
  refine ⟨h204, h0.trans i0, h1.trans ik, h2.trans im, h200.trans iz, hout.trans io,
    fun u => (haO 1 (by omega) (by omega) (by omega) (by omega) u).trans (i1a u),
    fun A hA hA' i => (haO A hA (by omega) (by omega) (by omega) i).trans (iA A hA hA' i),
    by rw [h201, iR, eR], by rw [h202, eL], ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [eR] at hc
    have := hRl c hc
    rw [ha2, ha4, if_neg (by omega)]
    exact ⟨by omega, this.2.1, this.2.2⟩
  · intro c hc
    rw [eL] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · have := hLl c hc
      rw [ha3, if_neg (by omega), ha4, if_neg (by omega)]
      exact ⟨by omega, this.2.1, this.2.2⟩
    · rw [ha3, if_pos rfl, ha4, if_pos rfl]; exact ⟨by omega, hin, rfl⟩
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    · obtain ⟨hp1, hp2⟩ := hpos u hu
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := hp1 h
        rw [ha4, if_neg (by omega), eR, ha2]
        exact ⟨a, b⟩
      · obtain ⟨a, b⟩ := hp2 h
        rw [ha4, if_neg (by omega), eL, ha3, if_neg (by omega)]
        exact ⟨by omega, b⟩
    · refine ⟨fun h => absurd h hin, fun _ => ?_⟩
      rw [ha4, if_pos rfl, eL, ha3, if_pos rfl]; exact ⟨by omega, rfl⟩
  · rw [add_mul, one_mul]; omega
set_option maxHeartbeats 2000000 in
theorem body2 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (σ₀ : HState)
    (h01 : ∀ u, σ₀.arr 1 u ≤ 1)
    (v : ℕ) (hv : v < n) (τ : HState) (hJ : J2 (n := n) σ₀ v τ) :
    HT (ctxOf G w) (fun σ => σ = τ.tick) BODY2
      (fun τ' => τ'.nat 204 = v ∧ v + 1 ≤ (ctxOf G w).M ∧
        J2 (n := n) σ₀ (v + 1) (τ'.setN 204 (v + 1)).tick) := by
  obtain ⟨i1, i0, ik, im, iz, io, i1a, iA, iR, iL, hRl, hLl, hpos, ic⟩ := id hJ
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hcRv := cR_le σ₀ v
  have hcLv := cL_le σ₀ v
  unfold BODY2
  apply HT.nget_s (by omega) (by omega) (by omega)
  intro Y e f o c
  simp only [tick_nat, i1, arr_tick, i1a] at e
  simp only [tick_nat] at f
  simp only [tick_out, tick_clk] at o c
  have yA : ∀ A j, Y.arr A j = τ.arr A j := fun A j => by
    simp only [arr_def]; exact f _ (by unfold arrAddr; omega)
  have y204 : Y.nat 204 = v := by rw [f 204 (by omega), i1]
  have y201 : Y.nat 201 = cR σ₀ v := by rw [f 201 (by omega), iR]
  have y202 : Y.nat 202 = cL σ₀ v := by rw [f 202 (by omega), iL]
  apply HT.ite' (by simp only [Cond.wf]; omega)
  · intro hin
    simp only [Cond.eval, tick_nat, f 200 (by omega), iz, e] at hin
    have hin1 : σ₀.arr 1 v = 1 := by have := h01 v; omega
    apply HT.nset_s (by omega) (by omega) (by omega)
    intro Z1 a1 n1 o1 c1
    simp only [tick_nat, y201, y204, arr_tick, yA] at a1
    apply HT.nset_s (by omega) (by omega) (by omega)
    intro Z2 a2 n2 o2 c2
    have z204 : Z1.nat 204 = v := by rw [n1 204 (by omega)]; simp [y204]
    have z201 : Z1.nat 201 = cR σ₀ v := by rw [n1 201 (by omega)]; simp [y201]
    rw [z204, z201] at a2
    apply HT.of_wp
    simp only [wp]
    refine ⟨by omega, by omega, by rw [n2 201 (by omega), z201, hM]; omega, ?_⟩
    have hnat : ∀ a, a < 1024 → a ≠ 205 → Z2.nat a = τ.nat a := fun a ha h5 => by
      rw [n2 a ha, n1 a ha]; simp only [tick_nat]; exact f a h5
    refine ⟨by simp; rw [hnat 204 (by omega) (by omega), i1], by rw [hM]; omega,
      J2_stepR σ₀ τ _ v hJ hin1 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp; exact hnat 0 (by omega) (by omega)
    · simp; exact hnat 1 (by omega) (by omega)
    · simp; exact hnat 2 (by omega) (by omega)
    · simp; exact hnat 200 (by omega) (by omega)
    · simp only [tick_out, setN_out]; rw [o2, o1]; simp only [tick_out]; exact o
    · intro j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 2 (by omega), a1 2 (by omega)]
      simp
    · intro j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 3 (by omega), a1 3 (by omega)]
      simp
    · intro j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 4 (by omega), a1 4 (by omega)]
      simp
    · intro A hA h2 h3 h4 j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 A hA, a1 A hA, if_neg (fun h => h4 h.1), if_neg (fun h => h2 h.1)]
    · simp; rw [n2 201 (by omega), z201]
    · simp; rw [hnat 202 (by omega) (by omega), iL]
    · simp only [tick_clk, setN_clk] at c1 c2 ⊢; omega
  · intro hin
    simp only [Cond.eval, tick_nat, f 200 (by omega), iz, e] at hin
    have hin1 : ¬ σ₀.arr 1 v = 1 := by omega
    apply HT.nset_s (by omega) (by omega) (by omega)
    intro Z1 a1 n1 o1 c1
    simp only [tick_nat, y202, y204, arr_tick, yA] at a1
    apply HT.nset_s (by omega) (by omega) (by omega)
    intro Z2 a2 n2 o2 c2
    have z204 : Z1.nat 204 = v := by rw [n1 204 (by omega)]; simp [y204]
    have z202 : Z1.nat 202 = cL σ₀ v := by rw [n1 202 (by omega)]; simp [y202]
    rw [z204, z202] at a2
    apply HT.of_wp
    simp only [wp]
    refine ⟨by omega, by omega, by rw [n2 202 (by omega), z202, hM]; omega, ?_⟩
    have hnat : ∀ a, a < 1024 → a ≠ 205 → Z2.nat a = τ.nat a := fun a ha h5 => by
      rw [n2 a ha, n1 a ha]; simp only [tick_nat]; exact f a h5
    refine ⟨by simp; rw [hnat 204 (by omega) (by omega), i1], by rw [hM]; omega,
      J2_stepL σ₀ τ _ v hJ hin1 (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp; exact hnat 0 (by omega) (by omega)
    · simp; exact hnat 1 (by omega) (by omega)
    · simp; exact hnat 2 (by omega) (by omega)
    · simp; exact hnat 200 (by omega) (by omega)
    · simp only [tick_out, setN_out]; rw [o2, o1]; simp only [tick_out]; exact o
    · intro j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 2 (by omega), a1 2 (by omega)]
      simp
    · intro j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 3 (by omega), a1 3 (by omega)]
      simp
    · intro j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 4 (by omega), a1 4 (by omega)]
      simp
    · intro A hA h2 h3 h4 j
      rw [arr_tick, arr_setN_var _ (by omega), arr_tick, arr_setN_var _ (by omega),
        a2 A hA, a1 A hA, if_neg (fun h => h4 h.1), if_neg (fun h => h3 h.1)]
    · simp; rw [hnat 201 (by omega) (by omega), iR]
    · simp; rw [n2 202 (by omega), z202]
    · simp only [tick_clk, setN_clk] at c1 c2 ⊢; omega
set_option maxHeartbeats 2000000 in
theorem EMIT2_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (τ : HState)
    (k : ℕ) (hk1 : τ.nat 1 = k) (hkn : k ≤ n) (hout : τ.out = []) :
    HT (ctxOf G w) (fun σ => σ = τ) EMIT2 (fun σ => σ.nat 0 = τ.nat 0 ∧ σ.nat 1 = k ∧
      σ.nat 2 = τ.nat 2 ∧ (∀ A j, σ.arr A j = τ.arr A j) ∧
      σ.out = ((List.range k).map (fun c => τ.arr 2 c)).reverse ++ [k] ∧
      σ.clk ≤ τ.clk + 3 + k * 4) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  unfold EMIT2
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, ?_⟩
  refine (HT.forUp (by omega) (by omega) k
    (fun r ρ => ρ.nat 206 = r ∧ ρ.nat 0 = τ.nat 0 ∧ ρ.nat 1 = k ∧ ρ.nat 2 = τ.nat 2 ∧
      (∀ A j, ρ.arr A j = τ.arr A j) ∧
      ρ.out = ((List.range r).map (fun c => τ.arr 2 c)).reverse ++ [k] ∧
      ρ.clk ≤ τ.clk + 2 + r * 4) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro r ρ h; exact ⟨h.1, h.2.2.1⟩
  · intro r hr ρ ⟨j1, j0, jk, j2, jA, jo, jc⟩
    apply HT.nget_s (by omega) (by omega) (by omega)
    intro Y e f o c
    simp only [tick_nat, j1, arr_tick, jA] at e
    simp only [tick_nat] at f
    simp only [tick_out, tick_clk] at o c
    apply HT.of_wp
    simp only [wp]
    refine ⟨by omega, ?_⟩
    refine ⟨by simp; rw [f 206 (by omega), j1], by rw [hM]; omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp; rw [f 0 (by omega), j0]
    · simp; rw [f 1 (by omega), jk]
    · simp; rw [f 2 (by omega), j2]
    · intro A j
      simp only [arr_def, setN_nat, tick_nat]
      rw [if_neg (by unfold arrAddr; omega), f _ (by unfold arrAddr; omega)]
      exact jA A j
    · simp only [setN_out, tick_out]
      rw [e, o, jo, List.range_succ, List.map_append, List.reverse_append]
      simp
    · simp only [setN_clk, tick_clk]; rw [add_mul, one_mul]; omega
  · refine ⟨by simp, by simp, by simp [hk1], by simp, ?_, ?_, by simp⟩
    · intro A j
      simp only [arr_def, setN_nat, tick_nat]
      rw [if_neg (by unfold arrAddr; omega)]
    · simp [hk1, hout]
  · rintro σ' ⟨ρ, ⟨j1, j0, jk, j2, jA, jo, jc⟩, rfl⟩
    exact ⟨j0, jk, j2, jA, jo, by simp only [tick_clk]; omega⟩
end PTSP.P2
namespace PTSP
open ProportionalTSP.Exact PTSP.P1 PTSP.P2
open scoped Classical
def phase2 : Stmt :=
  .seq (.nconst 200 0) (.seq (.nsub 2 0 1) (.seq (.nconst 201 0) (.seq (.nconst 202 0)
    (.seq (P1.forUp 204 0 P2.BODY2) P2.EMIT2))))
set_option maxHeartbeats 2000000 in
theorem phase2_pf : Phase2Spec phase2 := by
  intro n G w σ₀ hP1
  obtain ⟨p0, pout, p01, pn, pmis, pk, pz⟩ := hP1
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  obtain ⟨k, hkdef⟩ : ∃ k, σ₀.nat 1 = k := ⟨_, rfl⟩
  rw [hkdef] at pk
  have hkn : k ≤ n := by rw [pk]; simpa using Finset.card_le_univ (rSet (n := n) σ₀)
  refine HT.of_forall (fun σ h => ?_)
  subst σ
  unfold phase2
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine HT.bind (HT.forUp (by omega) (by omega) n (fun v τ => J2 (n := n) σ₀ v τ) ?_
    (fun v hv τ hJ => body2 G w σ₀ p01 v hv τ hJ) ?_ (Nat.zero_le _)) ?_
  · intro v τ h; exact ⟨h.1, h.2.1⟩
  · refine ⟨by simp, by simp [p0], by simp, by simp [p0, hkdef], by simp, by simp, ?_, ?_, by simp [cR_zero],
      by simp [cL_zero], ?_, ?_, ?_, by simp⟩
    · intro u
      simp only [arr_def, setN_nat, tick_nat]
      rw [if_neg (by unfold arrAddr; omega), if_neg (by unfold arrAddr; omega),
        if_neg (by unfold arrAddr; omega), if_neg (by unfold arrAddr; omega),
        if_neg (by unfold arrAddr; omega)]
    · intro A hA hA' i
      simp only [arr_def, setN_nat, tick_nat]
      rw [if_neg (by unfold arrAddr; omega), if_neg (by unfold arrAddr; omega),
        if_neg (by unfold arrAddr; omega), if_neg (by unfold arrAddr; omega),
        if_neg (by unfold arrAddr; omega)]
    · intro c hc; rw [cR_zero] at hc; omega
    · intro c hc; rw [cL_zero] at hc; omega
    · intro u hu; omega
  rintro S ⟨τ, hJ, rfl⟩
  obtain ⟨i1, i0, ik, im, iz, io, i1a, iA, iR, iL, hRl, hLl, hpos, ic⟩ := hJ
  have hcR : cR σ₀ n = k := by rw [cR_n, ← pk]
  have hcL : cL σ₀ n = n - k := by have := cR_add_cL σ₀ n; omega
  rw [hcR] at hRl hpos
  rw [hcL] at hLl hpos
  refine (EMIT2_spec G w τ.tick k (by simp [ik, hkdef]) hkn (by simp [io, pout])).post ?_
  rintro σF ⟨f0, f1, f2, fA, fo, fc⟩
  simp only [tick_nat, arr_tick, tick_clk] at f0 f2 fA fo fc
  let fR : Fin k → Fin n := fun r => ⟨τ.arr 2 r, (hRl r r.2).1⟩
  let fL : Fin (n - k) → Fin n := fun l => ⟨τ.arr 3 l, (hLl l l.2).1⟩
  let f : Vertex (n - k) k → Fin n := Sum.elim fL fR
  have hinj : Function.Injective f := by
    rintro (l1 | r1) (l2 | r2) h
    · simp only [f, Sum.elim_inl, fL, Fin.mk.injEq] at h
      have e1 := (hLl l1 l1.2).2.2
      have e2 := (hLl l2 l2.2).2.2
      rw [h] at e1; exact congrArg Sum.inl (Fin.ext (e1.symm.trans e2))
    · simp only [f, Sum.elim_inl, Sum.elim_inr, fL, fR, Fin.mk.injEq] at h
      exact absurd ((hRl r2 r2.2).2.1) (h ▸ (hLl l1 l1.2).2.1)
    · simp only [f, Sum.elim_inl, Sum.elim_inr, fL, fR, Fin.mk.injEq] at h
      have a := (hLl l2 l2.2).2.1
      rw [← h] at a
      exact absurd (hRl r1 r1.2).2.1 a
    · simp only [f, Sum.elim_inr, fR, Fin.mk.injEq] at h
      have e1 := (hRl r1 r1.2).2.2
      have e2 := (hRl r2 r2.2).2.2
      rw [h] at e1; exact congrArg Sum.inr (Fin.ext (e1.symm.trans e2))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp; omega⟩
  let ρ : Vertex (n - k) k ≃ Fin n := Equiv.ofBijective f hbij
  have ρR : ∀ r, ρ (.inr r) = fR r := fun r => rfl
  have ρL : ∀ l, ρ (.inl l) = fL l := fun l => rfl
  have himg : Finset.univ.image (fun r : Fin k => ρ (.inr r)) = rSet (n := n) σ₀ := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, rSet, Finset.mem_filter, ρR]
    constructor
    · rintro ⟨r, rfl⟩; exact (hRl r r.2).2.1
    · intro hu
      obtain ⟨a, b⟩ := (hpos u u.2).1 hu
      exact ⟨⟨τ.arr 4 u, a⟩, Fin.ext b⟩
  refine ⟨⟨n - k, k, ρ, ⟨by rw [f0, i0], f1, by rw [f2, im, hkdef], ?_, ?_, ?_, ?_⟩, himg ▸ pmis, ?_, ?_⟩, ?_⟩
  · intro l; rw [fA, ρL]
  · intro r; rw [fA, ρR]
  · intro l; rw [fA, ρL]; exact (hLl l l.2).2.2
  · intro r; rw [fA, ρR]; exact (hRl r r.2).2.2
  · have e : (List.finRange k).map (fun r => ((ρ (.inr r) : Fin n) : ℕ)) =
        (List.range k).map (fun c => τ.arr 2 c) := by
      rw [← finRange_map_val k (fun c => τ.arr 2 c)]
      apply List.map_congr_left
      intro r _
      rw [ρR]
    rw [fo, List.reverse_append, List.reverse_reverse, e]
    rfl
  · intro A hA hA' i; rw [fA, iA A hA hA']; exact pz A hA (by omega) i
  · have : 6 + 8 * n + 3 + k * 4 ≤ pf n := by
      unfold pf
      have : (n + 1) ≤ (n + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
      nlinarith
    omega
end PTSP

end


