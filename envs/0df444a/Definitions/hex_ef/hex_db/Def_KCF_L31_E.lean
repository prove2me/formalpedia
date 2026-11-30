-- Prove2me | Definitions.hex_ef.hex_db.Def_KCF_L31_E
-- name    : KCF_L31_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:00.829336+00:00
-- url     : https://prove2.me/theorems/efdba2b8-dab3-5444-b6a1-2f150c01c361
-- title:
--   Accepting a color
-- statement:
--   The invariants of the search of Lemma 3.1 and the routine that accepts a color $c$ for the current vertex $v$: it records $c$ in the output and replaces the current instance by $I[v\mapsto\{c\}]$.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_f6.hex_e2.Def_KCF_L31_D

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem fixI_succ (I : ListInstance) (w : ℕ) (f : ℕ → ℕ) :
    fixI I (w + 1) f = rInst (fixI I w f) w (f w) := by
  rw [rInst_fixI, Function.update_eq_self]

theorem fixI_congr (I : ListInstance) (w : ℕ) (f g : ℕ → ℕ) (h : ∀ u < w, f u = g u) :
    fixI I w f = fixI I w g := by
  unfold fixI
  simp only [ListInstance.mk.injEq, heq_eq_eq, true_and]
  funext u
  split_ifs with hu
  · rw [h u hu]
  · rfl

theorem fixI_le (I : ListInstance) (f : ℕ → ℕ) : ∀ w, (∀ u < w, u < I.n → f u ∈ LN I u) →
    (encList (fixI I w f)).length ≤ (encList I).length ∧
      bitSize (encList (fixI I w f)) ≤ bitSize (encList I)
  | 0, _ => by rw [fixI_zero]; exact ⟨le_rfl, le_rfl⟩
  | w + 1, hf => by
    have ih := fixI_le I f w (fun u hu => hf u (by omega))
    rw [fixI_succ]
    have hc : w < (fixI I w f).n → f w ∈ LN (fixI I w f) w := fun h => by
      rw [LN_fixI, if_neg (by omega)]; exact hf w (by omega) h
    exact ⟨(length_rInst_le _ _ _ hc).trans ih.1, (bitSize_rInst_le _ _ _ hc).trans ih.2⟩

def sumS (I : ListInstance) (v : ℕ) : ℕ := ∑ u ∈ Finset.range v, szN I u

theorem sumS_le (I : ListInstance) (v : ℕ) (hv : v ≤ I.n) : sumS I v + v ≤ (encList I).length := by
  have h := offN_le_len I v hv
  unfold offN at h; unfold sumS
  have : ∑ u ∈ Finset.range v, (1 + szN I u) = v + ∑ u ∈ Finset.range v, szN I u := by
    rw [Finset.sum_add_distrib]; simp
  omega

theorem sumS_succ (I : ListInstance) (v : ℕ) : sumS I (v + 1) = sumS I v + szN I v := by
  simp [sumS, Finset.sum_range_succ]

def TPRE : St := .seq (.asg 50 (.rd (.add (.add (.v 47) (.c 1)) (.v 46))))
  (.seq (.asg 77 (.add (.v 77) (.c 1))) (.asg 52 (.c 0)))

def ACCEPT : St :=
  .seq (.asg 49 (.c 1)) (.seq (.wr (.add (.add (.v 18) (.c 1)) (.v 45)) (.v 50))
    (.seq (.asg 53 (.v 43)) (.seq (.asg 43 (.add (.v 43) (.v 42))) (.seq (.asg 60 (.v 44))
      (.seq (.asg 61 (.v 53)) (.seq (.asg 62 (.v 45)) (.seq (.asg 63 (.v 50))
        (.seq REPL (.asg 44 (.add (.v 53) (.c 1)))))))))))

def TPOST : St := St.ifLe (.add (.v 41) (.c 1)) (.mul (.c 2) (.v 52)) ACCEPT

def TEST (P : Program) : PS := .seq (.st TPRE) (.seq (PS.forL 51 (.v 41) (TRIAL P)) (.st TPOST))

noncomputable def fOf (cx : Ctx) (σ : ℕ → ℤ) (u : ℕ) : ℕ := (σ (cx.OB + 1 + u)).toNat

structure SB (cx : Ctx) (σ : ℕ → ℤ) : Prop where
  h16 : σ 16 = cx.L
  h17 : σ 17 = cx.inB
  h18 : σ 18 = cx.OB
  hin : ∀ j, j < cx.L → σ (cx.inB + j) = cx.x.getD j 0
  h40 : σ 40 = cx.I.n
  h41 : σ 41 = cx.R
  h42 : σ 42 = cx.ST
  hOB : σ cx.OB = 0
  hNB : ∃ NB : ℕ, σ 43 = NB ∧ cx.NB0 ≤ NB ∧ ∀ a, NB ≤ a → σ a = 0

def JReg (cx : Ctx) (w : ℕ) (f : ℕ → ℕ) (CUR : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ j, j < (encList (fixI cx.I w f)).length → σ (CUR + j) = (encList (fixI cx.I w f)).getD j 0) ∧
    (∃ NB : ℕ, σ 43 = NB ∧ CUR + (encList (fixI cx.I w f)).length ≤ NB) ∧
    (CUR + (encList (fixI cx.I w f)).length ≤ cx.OB ∨ cx.NB0 ≤ CUR)

structure CI (cx : Ctx) (v k : ℕ) (σ : ℕ → ℤ) : Prop where
  sb : SB cx σ
  hv : v < cx.I.n
  hk : k ≤ szN cx.I v
  h45 : σ 45 = v
  h47 : σ 47 = cx.inB + offN cx.I v
  h48 : σ 48 = szN cx.I v
  hfail : σ 78 = 0 ∨ σ 78 = 1
  hacc : σ 49 = 0 ∨ σ 49 = 1
  hfa : σ 78 = 1 → σ 49 = 1
  hTD : ∃ TD m : ℕ, σ 77 = TD ∧ TD ≤ sumS cx.I v + k ∧ σ 43 = cx.NB0 + m * cx.ST ∧
    m ≤ TD * (cx.R + 1)
  hJ : σ 78 = 0 → (∀ u < v, 0 ≤ σ (cx.OB + 1 + u) ∧ fOf cx σ u ∈ LN cx.I u) ∧
    (σ 49 = 1 → 0 ≤ σ (cx.OB + 1 + v) ∧ fOf cx σ v ∈ LN cx.I v) ∧
    ∃ CUR : ℕ, σ 44 = CUR ∧ 100 ≤ CUR ∧ JReg cx (if σ 49 = 0 then v else v + 1) (fOf cx σ) CUR σ

def GoodC (cx : Ctx) (v k : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 78 = 0 ∧ (∀ u < v, fOf cx σ u ∈ LN cx.I u) ∧
    if σ 49 = 0 then ListColorable (fixI cx.I v (fOf cx σ)) ∧
      ∃ j, k ≤ j ∧ j < szN cx.I v ∧
        ListColorable (fixI cx.I (v + 1) (Function.update (fOf cx σ) v (colN cx.I v j)))
    else fOf cx σ v ∈ LN cx.I v ∧ ListColorable (fixI cx.I (v + 1) (fOf cx σ))

noncomputable def hC (cx : Ctx) (δ : ℝ) (v k : ℕ) (σ : ℕ → ℤ) : ℝ :=
  (if GoodC cx v k σ then 1 else 0) + δ * (σ 77).toNat - δ * cx.L

def OracleOK (cx : Ctx) (Bi : ℕ) (e : ℝ) : Prop :=
  ∀ w (f : ℕ → ℕ), w ≤ cx.I.n → (∀ u < w, f u ∈ LN cx.I u) →
    ∃ By, By ≤ Bi ∧ AllRunsBounded cx.P cx.q (encList (fixI cx.I w f)) By ∧
      (ListColorable (fixI cx.I w f) → 1 - e ≤ coinFrac cx.P (encList (fixI cx.I w f)) By (· = [1])) ∧
      (¬ ListColorable (fixI cx.I w f) →
        1 - e ≤ coinFrac cx.P (encList (fixI cx.I w f)) By (· = [0])) ∧
      cx.q.eval (bitSize (encList (fixI cx.I w f))) ≤ cx.E

def Room (cx : Ctx) : Prop :=
  4 * (2 ^ cx.E + cx.NB0 + (cx.L + 1) * (cx.R + 1) * cx.ST + CPof cx.P) + 4 * cx.L + 200 < 2 ^ cx.W

def AX (cx : Ctx) (v a : ℕ) : Prop :=
  a = 43 ∨ a = 44 ∨ a = 49 ∨ a = 53 ∨ (60 ≤ a ∧ a ≤ 68) ∨ a = cx.OB + 1 + v

set_option maxHeartbeats 2000000 in
theorem accept_ht (cx : Ctx) (v col : ℕ) (f : ℕ → ℕ) (NB CUR : ℕ) (σ2 : ℕ → ℤ)
    (h18 : σ2 18 = cx.OB) (h40 : σ2 40 = cx.I.n) (h42 : σ2 42 = cx.ST) (h43 : σ2 43 = NB)
    (h44 : σ2 44 = CUR) (h45 : σ2 45 = v) (h50 : σ2 50 = col)
    (hz : ∀ a, NB ≤ a → σ2 a = 0) (hcur : 100 ≤ CUR)
    (hJ : ∀ j, j < (encList (fixI cx.I v f)).length →
      σ2 (CUR + j) = (encList (fixI cx.I v f)).getD j 0)
    (hcNB : CUR + (encList (fixI cx.I v f)).length ≤ NB)
    (hsep : CUR + (encList (fixI cx.I v f)).length ≤ cx.OB ∨ cx.NB0 ≤ CUR)
    (hcol : col ∈ LN cx.I v) (hv : v < cx.I.n) (hOBNB : cx.OB + 1 + v < NB)
    (hlen : (encList (fixI cx.I v f)).length ≤ cx.L)
    (hroom : NB + cx.ST + 2 * cx.L + 100 < 2 ^ cx.W) (hSTL : cx.L + 2 ≤ cx.ST) :
    SHT cx.W ACCEPT (· = σ2)
      (fun σ => (∀ a, 16 ≤ a → a < NB → ¬ AX cx v a → σ a = σ2 a) ∧ σ 49 = 1 ∧
        σ (cx.OB + 1 + v) = col ∧ σ 43 = (NB + cx.ST : ℕ) ∧ σ 44 = (NB + 1 : ℕ) ∧
        (∀ j, j < (encList (fixI cx.I (v + 1) (Function.update f v col))).length →
          σ (NB + 1 + j) = (encList (fixI cx.I (v + 1) (Function.update f v col))).getD j 0) ∧
        (∀ a, NB + 1 + (encList (fixI cx.I (v + 1) (Function.update f v col))).length ≤ a → σ a = 0))
      (2 + 7 + 2 + 4 + 2 + 2 + 2 + 2 + (CREPL cx.I.n (encList (fixI cx.I v f)).length + 4)) := by
  set J := fixI cx.I v f with hJdef
  have hy : rInst J v col = fixI cx.I (v + 1) (Function.update f v col) := by rw [hJdef, rInst_fixI]
  rw [← hy]
  have hylen : (encList (rInst J v col)).length ≤ (encList J).length := by
    apply length_rInst_le; intro _; rw [hJdef, LN_fixI, if_neg (by omega)]; exact hcol
  have hNB0 : cx.NB0 = cx.OB + cx.L + 2 := rfl
  have hOB : cx.OB = cx.inB + cx.L := rfl
  have hinB : cx.inB = 16 * cx.L + 64 := rfl
  have hL1' : 1 ≤ cx.L := by
    show 1 ≤ (encList cx.I).length
    rw [encList_length, offN]; omega
  have hOB80 : 80 ≤ cx.OB := by omega
  have hW1 : ((NB : ℤ) + 1) < 2 ^ cx.W := by exact_mod_cast (by omega : NB + 1 < 2 ^ cx.W)
  let Q1 : (ℕ → ℤ) → Prop := fun σ1 => RPre J v col CUR NB cx.W σ1 ∧
    (∀ a, 16 ≤ a → a < NB → ¬ AX cx v a → σ1 a = σ2 a) ∧ σ1 49 = 1 ∧ σ1 (cx.OB + 1 + v) = col ∧
    σ1 43 = (NB + cx.ST : ℕ) ∧ σ1 53 = (NB : ℕ)
  have hA8 : ∀ σ, σ = σ2 →
      wp cx.W (.seq (.asg 49 (.c 1)) (.seq (.wr (.add (.add (.v 18) (.c 1)) (.v 45)) (.v 50))
        (.seq (.asg 53 (.v 43)) (.seq (.asg 43 (.add (.v 43) (.v 42))) (.seq (.asg 60 (.v 44))
          (.seq (.asg 61 (.v 53)) (.seq (.asg 62 (.v 45)) (.asg 63 (.v 50))))))))) Q1 σ := by
    rintro σ rfl
    have hL1 : 1 ≤ cx.L := by
      show 1 ≤ (encList cx.I).length
      rw [encList_length, offN]; omega
    have hOB70 : 80 ≤ cx.OB := by omega
    have n1 : ∀ r : ℕ, r < 80 → ¬ (r = cx.OB + 1 + v) := fun r hr h => by omega
    have q4 : (((cx.OB : ℤ) + 1 + (v : ℤ))).toNat = cx.OB + 1 + v := by omega
    have hW0 : 200 < 2 ^ cx.W := by omega
    simp only [wp, Ex.ok, Ex.eval, Function.update_apply, Nat.reduceEqDiff, reduceIte, h18, h43, h42,
      h44, h45, h50, q4, n1 49 (by norm_num), n1 43 (by norm_num), n1 42 (by norm_num),
      n1 44 (by norm_num), n1 45 (by norm_num), n1 50 (by norm_num), n1 53 (by norm_num),
      n1 40 (by norm_num), if_false]
    have hvL : v < cx.L := by
      have := nn_le_len cx.I
      have : v < cx.I.n * cx.I.n := by nlinarith
      show v < (encList cx.I).length
      omega
    and_intros
    all_goals try omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_, by omega, by omega, fun a ha => ?_, fun _ => ?_, ?_⟩
      · simp only [Function.update_apply]; split_ifs <;> first | omega | (rw [h40]; rfl)
      · simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
      · simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
      · simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
      · simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
      · rcases hsep with h | h <;>
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)] <;> exact hJ j hj
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hz a ha
      · rw [hJdef, LN_fixI, if_neg (by omega)]; exact hcol
      · omega
    · intro a ha ha' hAX
      simp only [AX, not_or] at hAX
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; push_cast; ring
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  let Q2 : (ℕ → ℤ) → Prop := fun σ =>
    (∀ a, 16 ≤ a → a < NB → ¬ AX cx v a → σ a = σ2 a) ∧ σ 49 = 1 ∧ σ (cx.OB + 1 + v) = col ∧
      σ 43 = (NB + cx.ST : ℕ) ∧ σ 53 = (NB : ℕ) ∧
      ∀ j, σ (NB + 1 + j) = if j < (encList (rInst J v col)).length then
        (encList (rInst J v col)).getD j 0 else 0
  have r1 : SHT cx.W REPL Q1 Q2 (CREPL J.n (encList J).length) := by
    apply SHT.of_forall'
    rintro σ1 ⟨hR, hfr, h49, hob, h431, h531⟩
    refine (repl_ht hR).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hF, h0, h1⟩
    have g : ∀ a, a < NB → (a < 64 ∨ 68 < a) → σ a = σ1 a := hF
    refine ⟨fun a ha ha' hT => ?_, ?_, ?_, ?_, ?_, h1⟩
    · simp only [AX, not_or] at hT
      rw [g a (by omega) (by omega)]; exact hfr a ha ha' (by simp only [AX, not_or]; exact hT)
    · rw [g 49 (by omega) (by omega)]; exact h49
    · rw [g _ (by omega) (by omega)]; exact hob
    · rw [g 43 (by omega) (by omega)]; exact h431
    · rw [g 53 (by omega) (by omega)]; exact h531
  have r2 : SHT cx.W (.asg 44 (.add (.v 53) (.c 1))) Q2
      (fun σ => (∀ a, 16 ≤ a → a < NB → ¬ AX cx v a → σ a = σ2 a) ∧ σ 49 = 1 ∧
        σ (cx.OB + 1 + v) = col ∧ σ 43 = (NB + cx.ST : ℕ) ∧ σ 44 = (NB + 1 : ℕ) ∧
        (∀ j, j < (encList (rInst J v col)).length →
          σ (NB + 1 + j) = (encList (rInst J v col)).getD j 0) ∧
        (∀ a, NB + 1 + (encList (rInst J v col)).length ≤ a → σ a = 0)) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hfr, h49, hob, h431, h531, h1⟩
    simp only [Ex.ok, Ex.eval, h531]
    refine ⟨by norm_num, ⟨by norm_num, by simp; rintro h; rw [h] at hW1; norm_num at hW1; omega, by omega⟩, fun a ha ha' hT => ?_, ?_, ?_, ?_, ?_,
      fun j hj => ?_, fun a ha => ?_⟩
    · rw [Function.update_of_ne (by simp only [AX] at hT; omega)]; exact hfr a ha ha' hT
    · rw [Function.update_of_ne (by omega)]; exact h49
    · rw [Function.update_of_ne (by omega)]; exact hob
    · rw [Function.update_of_ne (by omega)]; exact h431
    · rw [Function.update_self]; push_cast; ring
    · rw [Function.update_of_ne (by omega), h1 j, if_pos hj]
    · rw [Function.update_of_ne (by omega), show a = NB + 1 + (a - NB - 1) by omega, h1, if_neg (by omega)]
  have w := fun (s : St) (Q : (ℕ → ℤ) → Prop) (h : s.dok = true) => SHT.wp_sound (W := cx.W) s Q h
  refine (SHT.seq (w _ _ (by simp [St.dok, Ex.depth])) (SHT.seq (w _ _ (by simp [St.dok, Ex.depth]))
    (SHT.seq (w _ _ (by simp [St.dok, Ex.depth])) (SHT.seq (w _ _ (by simp [St.dok, Ex.depth]))
    (SHT.seq (w _ _ (by simp [St.dok, Ex.depth])) (SHT.seq (w _ _ (by simp [St.dok, Ex.depth]))
    (SHT.seq (w _ _ (by simp [St.dok, Ex.depth])) (SHT.seq (w (.asg 63 (.v 50)) Q1
      (by simp [St.dok, Ex.depth])) (SHT.seq r1 r2))))))))).mono hA8 (fun _ h => h) ?_
  simp only [St.cost, Ex.size, hJdef, fixI_n]; omega

theorem psi_start (R L : ℕ) (ρ δ : ℝ) (hρ : 0 ≤ ρ) (hδ : (1 / 2 : ℝ) ^ R * ρ ^ R ≤ δ)
    (G b : Prop) (TD : ℕ) :
    (if G then (1 : ℝ) else 0) + δ * TD - δ * L ≤ Ψ R L ρ δ G b 0 0 (TD + 1) := by
  unfold Ψ
  have h0 : (if b then 0 - 0 else 0) = 0 := by split_ifs <;> rfl
  rw [h0, pow_zero, one_mul, Nat.sub_zero]
  have hp : 0 ≤ (1 / 2 : ℝ) ^ R * ρ ^ R := by positivity
  push_cast
  split_ifs <;> nlinarith

theorem psi_end (R L : ℕ) (ρ δ : ℝ) (G b : Prop) (Y TD : ℕ) (hY : Y ≤ R) :
    Ψ R L ρ δ G b R Y TD ≤ (if G ∧ (b ↔ R + 1 ≤ 2 * Y) then (1 : ℝ) else 0) + δ * TD - δ * L := by
  unfold Ψ
  rw [Nat.sub_self, pow_zero, mul_one]
  have hB : ¬ (b ↔ R + 1 ≤ 2 * Y) → R ≤ 2 * (if b then R - Y else Y) := by
    intro hc
    by_cases hb : b
    · rw [if_pos hb]; have : ¬ R + 1 ≤ 2 * Y := fun h => hc ⟨fun _ => h, fun _ => hb⟩; omega
    · rw [if_neg hb]
      have : R + 1 ≤ 2 * Y := by
        by_contra h; exact hc ⟨fun h' => absurd h' hb, fun h' => absurd h' h⟩
      omega
  generalize (if b then R - Y else Y) = B at hB ⊢
  have hpos : 0 ≤ (4 : ℝ) ^ B * (1 / 2 : ℝ) ^ R := by positivity
  by_cases hG : G
  · by_cases hc : (b ↔ R + 1 ≤ 2 * Y)
    · simp only [if_pos hG, if_pos (show G ∧ (b ↔ R + 1 ≤ 2 * Y) from ⟨hG, hc⟩)]; linarith
    · simp only [if_pos hG, if_neg (show ¬ (G ∧ (b ↔ R + 1 ≤ 2 * Y)) from fun h => hc h.2)]
      have h4 : (2 : ℝ) ^ R ≤ 4 ^ B := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (hB hc)
      have h1 : (2 : ℝ) ^ R * (1 / 2) ^ R = 1 := by rw [← mul_pow]; norm_num
      have h5 : (2 : ℝ) ^ R * (1 / 2) ^ R ≤ 4 ^ B * (1 / 2) ^ R :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      linarith
  · simp only [if_neg hG, if_neg (show ¬ (G ∧ (b ↔ R + 1 ≤ 2 * Y)) from fun h => hG h.1)]; linarith

theorem OB_ge (cx : Ctx) : 80 ≤ cx.OB ∧ cx.inB = 16 * cx.L + 64 ∧ cx.OB = cx.inB + cx.L ∧
    cx.NB0 = cx.OB + cx.L + 2 ∧ 1 ≤ cx.L ∧ cx.I.n ≤ cx.L ∧ cx.L + 2 ≤ cx.ST := by
  have hinB : cx.inB = 16 * cx.L + 64 := rfl
  have hOB : cx.OB = cx.inB + cx.L := rfl
  have hL1 : 1 ≤ cx.L := by
    show 1 ≤ (encList cx.I).length
    rw [encList_length, offN]; omega
  have hnL : cx.I.n ≤ cx.L := by
    have := nn_le_len cx.I
    have : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
    show cx.I.n ≤ (encList cx.I).length; omega
  have hST : cx.ST = 2 ^ cx.E + cx.L + CPof cx.P + 1 := rfl
  have := Nat.one_le_two_pow (n := cx.E)
  exact ⟨by omega, hinB, hOB, rfl, hL1, hnL, by omega⟩

theorem fOf_congr (cx : Ctx) (σ σ' : ℕ → ℤ) (u : ℕ) (h : σ (cx.OB + 1 + u) = σ' (cx.OB + 1 + u)) :
    fOf cx σ u = fOf cx σ' u := by simp [fOf, h]

theorem hC_inv16 (cx : Ctx) (δ : ℝ) (v k : ℕ) : Inv16 (hC cx δ v k) := by
  intro r r' h
  have hOB := (OB_ge cx).1
  have hf : fOf cx r = fOf cx r' := funext fun u => fOf_congr cx r r' u (h _ (by omega))
  unfold hC GoodC
  rw [hf, h 78 (by norm_num), h 49 (by norm_num), h 77 (by norm_num)]

theorem SB.transfer {cx : Ctx} {σ0 σ : ℕ → ℤ} (h : SB cx σ0)
    (hfr : ∀ a, (a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 40 ∨ a = 41 ∨ a = 42 ∨ (cx.inB ≤ a ∧ a ≤ cx.OB)) →
      σ a = σ0 a)
    (hNB : ∃ NB : ℕ, σ 43 = NB ∧ cx.NB0 ≤ NB ∧ ∀ a, NB ≤ a → σ a = 0) : SB cx σ := by
  have hOB : cx.OB = cx.inB + cx.L := rfl
  refine ⟨?_, ?_, ?_, fun j hj => ?_, ?_, ?_, ?_, ?_, hNB⟩
  · rw [hfr 16 (by omega)]; exact h.h16
  · rw [hfr 17 (by omega)]; exact h.h17
  · rw [hfr 18 (by omega)]; exact h.h18
  · rw [hfr _ (by omega)]; exact h.hin j hj
  · rw [hfr 40 (by omega)]; exact h.h40
  · rw [hfr 41 (by omega)]; exact h.h41
  · rw [hfr 42 (by omega)]; exact h.h42
  · rw [hfr _ (by omega)]; exact h.hOB

theorem forCost_mono {N N' S T T' : ℕ} (hN : N ≤ N') (h : T ≤ T') : forCost N S T ≤ forCost N' S T' := by
  unfold forCost; gcongr

theorem CREPL_mono (n : ℕ) {L L' : ℕ} (h : L ≤ L') : CREPL n L ≤ CREPL n L' := by
  have h1 : CRPO L ≤ CRPO L' := by
    unfold CRPO; have := forCost_mono (S := 3) h (le_refl RPC.cost); omega
  have h2 : CRPU L ≤ CRPU L' := by unfold CRPU; omega
  unfold CREPL
  have := forCost_mono (S := 1) (le_refl n) h2
  omega

end KColoringFaster.ListBootstrap.L31


