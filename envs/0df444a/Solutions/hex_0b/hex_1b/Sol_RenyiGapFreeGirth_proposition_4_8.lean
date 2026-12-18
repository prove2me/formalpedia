-- Prove2me | solution 1 for RenyiGapFreeGirth.proposition_4_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:39:40.10579+00:00
-- url     : https://prove2.me/submissions/650503a6-25b3-4361-a9a3-fd8f0dfd395b

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel
import Theorems.hex_74.hex_ea.Thm_RenyiGapFreeGirth_remark_4_2
import Theorems.hex_12.hex_53.Thm_RenyiGapFreeGirth_lemma_4_4
import Theorems.hex_7f.hex_63.Thm_RenyiGapFreeGirth_lemma_4_6
import Theorems.hex_6a.hex_05.Thm_RenyiGapFreeGirth_display_66

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace P48

/-! ### Free-group facts about letters -/

section FG
variable {k : ℕ}

lemma letterElt_eq_mk (j : Fin k) (b : Bool) : letterElt j b = FreeGroup.mk [(j, !b)] := by
  unfold letterElt
  cases b
  · simp [FreeGroup.of]
  · simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

lemma toWord_letterElt (j : Fin k) (b : Bool) : (letterElt j b).toWord = [(j, !b)] := by
  rw [letterElt_eq_mk, FreeGroup.toWord_mk]; rfl

lemma letterElt_ne_one (j : Fin k) (b : Bool) : letterElt j b ≠ 1 := by
  intro h
  have := congrArg FreeGroup.toWord h
  rw [toWord_letterElt, FreeGroup.toWord_one] at this
  exact List.cons_ne_nil _ _ this

lemma letterElt_inj {j j' : Fin k} {b b' : Bool} (h : letterElt j b = letterElt j' b') :
    j = j' ∧ b = b' := by
  have := congrArg FreeGroup.toWord h
  rw [toWord_letterElt, toWord_letterElt] at this
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  cases b <;> cases b' <;> simp_all

lemma letterElt_inv (j : Fin k) (b : Bool) : (letterElt j b)⁻¹ = letterElt j (!b) := by
  unfold letterElt; cases b <;> simp

lemma letter_mul_inv_toWord {j j' : Fin k} {b b' : Bool} (hne : ¬ (j = j' ∧ b = b')) :
    (letterElt j b * (letterElt j' b')⁻¹).toWord = [(j, !b), (j', b')] := by
  rw [letterElt_inv, letterElt_eq_mk, letterElt_eq_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk]
  simp only [List.cons_append, List.nil_append, Bool.not_not]
  rw [FreeGroup.reduce.cons, FreeGroup.reduce_singleton]
  simp only
  rw [if_neg]
  intro h
  apply hne
  refine ⟨h.1, ?_⟩
  have := h.2
  cases b <;> cases b' <;> simp_all

lemma letter_mul_inv_inj {j1 j1' j2 j2' : Fin k} {b1 b1' b2 b2' : Bool}
    (h1 : ¬ (j1 = j1' ∧ b1 = b1')) (h2 : ¬ (j2 = j2' ∧ b2 = b2'))
    (h : letterElt j1 b1 * (letterElt j1' b1')⁻¹ = letterElt j2 b2 * (letterElt j2' b2')⁻¹) :
    (j1 = j2 ∧ b1 = b2) ∧ (j1' = j2' ∧ b1' = b2') := by
  have := congrArg FreeGroup.toWord h
  rw [letter_mul_inv_toWord h1, letter_mul_inv_toWord h2] at this
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
  obtain ⟨⟨hj, hb⟩, ⟨hj', hb'⟩⟩ := this
  refine ⟨⟨hj, ?_⟩, ⟨hj', hb'⟩⟩
  cases b1 <;> cases b2 <;> simp_all

end FG

/-! ### The relative products `g_a g_{a'}^{-1}` for `r = 1` -/

section Rel
variable {k γ : ℕ}

/-- The colour of a branch label. -/
def al (s : Br k γ 1) : Fin γ := (s 0).1
/-- The letter of a branch label. -/
def Lt (s : Br k γ 1) : FreeGroup (Fin k) := letterElt (s 0).2.1 (s 0).2.2
/-- The relative product. -/
def rel (x : Br k γ 1 × Br k γ 1) : G k γ 1 := gs x.1 * (gs x.2)⁻¹
/-- The inverse letter. -/
def invB (s : Br k γ 1) : Br k γ 1 := fun _ => ((s 0).1, (s 0).2.1, !(s 0).2.2)

lemma br_ext {s t : Br k γ 1} (h : s 0 = t 0) : s = t := by
  funext i; rw [Subsingleton.elim i 0]; exact h

lemma br_eq_of {s t : Br k γ 1} (ha : al s = al t) (hl : Lt s = Lt t) : s = t := by
  apply br_ext
  obtain ⟨h1, h2⟩ := letterElt_inj hl
  exact Prod.ext ha (Prod.ext h1 h2)

lemma Lt_ne_one (s : Br k γ 1) : Lt s ≠ 1 := letterElt_ne_one _ _

lemma al_invB (s : Br k γ 1) : al (invB s) = al s := rfl
lemma Lt_invB (s : Br k γ 1) : Lt (invB s) = (Lt s)⁻¹ := by
  unfold Lt invB; rw [letterElt_inv]

lemma gs_apply (s : Br k γ 1) (l : Leg γ 1) : gs s l = if l.1 = al s then Lt s else 1 := by
  unfold gs al Lt
  rw [Subsingleton.elim l.2 0]

lemma rel_apply (x : Br k γ 1 × Br k γ 1) (a : Fin γ) :
    rel x (a, 0) = (if a = al x.1 then Lt x.1 else 1) * (if a = al x.2 then Lt x.2 else 1)⁻¹ := by
  unfold rel
  rw [Pi.mul_apply, Pi.inv_apply, gs_apply, gs_apply]

lemma rel_ext {x y : Br k γ 1 × Br k γ 1} (h : ∀ a : Fin γ, rel x (a, 0) = rel y (a, 0)) :
    rel x = rel y := by
  funext l
  have := h l.1
  rw [show l = (l.1, 0) from Prod.ext rfl (Subsingleton.elim _ _)]
  exact this

lemma Lt_mul_inv_ne_one {s t : Br k γ 1} (ha : al s = al t) (hne : s ≠ t) :
    Lt s * (Lt t)⁻¹ ≠ 1 := by
  intro h
  apply hne
  exact br_eq_of ha (mul_inv_eq_one.mp h)

/-- Type D: `rel (t, t') = 1 ↔ t = t'`. -/
lemma rel_eq_one_iff (t t' : Br k γ 1) : rel (t, t') = 1 ↔ t = t' := by
  constructor
  · intro h
    by_contra hne
    have h1 := congrFun h (al t, 0)
    rw [rel_apply] at h1
    simp only [if_true, Pi.one_apply] at h1
    by_cases ha : al t = al t'
    · rw [if_pos ha] at h1
      exact Lt_mul_inv_ne_one ha hne h1
    · rw [if_neg ha, inv_one, mul_one] at h1
      exact Lt_ne_one t h1
  · rintro rfl
    unfold rel; exact mul_inv_cancel _

/-- Type O: different colours. -/
lemma rel_eq_iff_O {s s' : Br k γ 1} (hss : al s ≠ al s') (t t' : Br k γ 1) :
    rel (t, t') = rel (s, s') ↔ (t = s ∧ t' = s') ∨ (t = invB s' ∧ t' = invB s) := by
  constructor
  · intro h
    have hA := congrFun h (al s, 0)
    have hA' := congrFun h (al s', 0)
    rw [rel_apply, rel_apply] at hA hA'
    simp only [if_true, if_neg hss, if_neg (Ne.symm hss), inv_one, mul_one, one_mul] at hA hA'
    by_cases htt : al t = al t'
    · exfalso
      by_cases h1 : al s = al t
      · have h2 : al s' ≠ al t := fun h2 => hss (h1.trans h2.symm)
        rw [if_neg h2, if_neg (htt ▸ h2), inv_one, mul_one] at hA'
        exact Lt_ne_one s' (inv_eq_one.mp hA'.symm)
      · rw [if_neg h1, if_neg (htt ▸ h1), inv_one, mul_one] at hA
        exact Lt_ne_one s hA.symm
    · by_cases h1 : al s = al t
      · have h1' : al s ≠ al t' := fun h => htt (h1.symm.trans h)
        rw [if_pos h1, if_neg h1', inv_one, mul_one] at hA
        have h2 : al s' ≠ al t := fun h2 => hss (h1.trans h2.symm)
        rw [if_neg h2, one_mul] at hA'
        by_cases h3 : al s' = al t'
        · rw [if_pos h3] at hA'
          left
          exact ⟨br_eq_of h1.symm hA, br_eq_of h3.symm (inv_injective hA')⟩
        · rw [if_neg h3, inv_one] at hA'
          exact absurd (inv_eq_one.mp hA'.symm) (Lt_ne_one s')
      · by_cases h1' : al s = al t'
        · rw [if_neg h1, if_pos h1', one_mul] at hA
          right
          by_cases h2 : al s' = al t
          · rw [if_pos h2] at hA'
            have h2' : al s' ≠ al t' := fun h => hss (h1'.trans h.symm)
            rw [if_neg h2', inv_one, mul_one] at hA'
            refine ⟨br_eq_of (by rw [al_invB]; exact h2.symm) (by rw [Lt_invB]; exact hA'), ?_⟩
            refine br_eq_of (by rw [al_invB]; exact h1'.symm) ?_
            rw [Lt_invB, ← hA, inv_inv]
          · rw [if_neg h2, one_mul] at hA'
            have h2' : al s' ≠ al t' := fun h => hss (h1'.trans h.symm)
            rw [if_neg h2', inv_one] at hA'
            exact absurd (inv_eq_one.mp hA'.symm) (Lt_ne_one s')
        · rw [if_neg h1, if_neg h1', inv_one, mul_one] at hA
          exact absurd hA.symm (Lt_ne_one s)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply rel_ext
      intro a
      rw [rel_apply, rel_apply]
      simp only [al_invB, Lt_invB]
      by_cases h1 : a = al s
      · subst h1
        simp [hss]
      · by_cases h2 : a = al s'
        · subst h2; simp [h1]
        · simp [h1, h2]

/-- Type P: same colour, different letters. -/
lemma rel_eq_iff_P {s s' : Br k γ 1} (hss : al s = al s') (hne : s ≠ s') (t t' : Br k γ 1) :
    rel (t, t') = rel (s, s') ↔ t = s ∧ t' = s' := by
  constructor
  · intro h
    have hval : ∀ a : Fin γ, rel (s, s') (a, 0) = if a = al s then Lt s * (Lt s')⁻¹ else 1 := by
      intro a; rw [rel_apply]; simp only [← hss]; split_ifs <;> simp
    have hne1 := Lt_mul_inv_ne_one hss hne
    by_cases htt : t = t'
    · subst htt
      have := (rel_eq_one_iff t t).mpr rfl
      rw [this] at h
      have h2 := congrFun h (al s, 0)
      rw [hval, if_pos rfl] at h2
      exact absurd h2.symm hne1
    · by_cases ha : al t = al t'
      · have h2 := congrFun h (al t, 0)
        rw [hval, rel_apply] at h2
        simp only [if_true, ← ha] at h2
        have hne2 := Lt_mul_inv_ne_one ha htt
        by_cases h3 : al t = al s
        · rw [if_pos h3] at h2
          have := letter_mul_inv_inj (j1 := (t 0).2.1) (b1 := (t 0).2.2) (j1' := (t' 0).2.1)
            (b1' := (t' 0).2.2) (j2 := (s 0).2.1) (b2 := (s 0).2.2) (j2' := (s' 0).2.1)
            (b2' := (s' 0).2.2) ?_ ?_ h2
          · obtain ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩ := this
            refine ⟨br_ext (Prod.ext h3 (Prod.ext h4 h5)), br_ext (Prod.ext ?_ (Prod.ext h6 h7))⟩
            show al t' = al s'
            rw [← ha, h3, hss]
          · intro hh; apply htt; exact br_eq_of ha (by unfold Lt; rw [hh.1, hh.2])
          · intro hh; apply hne; exact br_eq_of hss (by unfold Lt; rw [hh.1, hh.2])
        · rw [if_neg h3] at h2
          exact absurd h2 hne2
      · exfalso
        have h2 := congrFun h (al t, 0)
        rw [hval, rel_apply] at h2
        simp only [if_true, if_neg ha, inv_one, mul_one] at h2
        have h3 := congrFun h (al t', 0)
        rw [hval, rel_apply] at h3
        simp only [if_true, if_neg (Ne.symm ha), one_mul] at h3
        by_cases h4 : al t = al s
        · by_cases h5 : al t' = al s
          · exact ha (h4.trans h5.symm)
          · rw [if_neg h5] at h3
            exact Lt_ne_one t' (inv_eq_one.mp h3)
        · rw [if_neg h4] at h2
          exact Lt_ne_one t h2
  · rintro ⟨rfl, rfl⟩; rfl

end Rel

/-! ### Entries of `Z_F` -/

section Z
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma trace_mul_single_mul (A B : Matrix ι ι ℂ) (i j : ι) :
    (A * Matrix.single i j (1 : ℂ) * B).trace = (B * A) j i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_single]
  simp

lemma toC_apply (M : Matrix ι ι ℝ) (i j : ι) : toC M i j = ((M i j : ℝ) : ℂ) := rfl

lemma toC_mul' (A B : Matrix ι ι ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma toC_one' : toC (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

lemma toC_sub' (A B : Matrix ι ι ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

lemma toC_conjTranspose' (A : Matrix ι ι ℝ) : (toC A)ᴴ = toC Aᵀ := by
  ext i j; simp [toC, conjTranspose_apply, transpose_apply]

/-- `Φ_F(E_ij)` entrywise. -/
lemma chan_single (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (i j : ι) (s t : κ) :
    chanForm W F (Matrix.single i j (1 : ℂ)) s t =
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) +
        if s = t then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0 : ℝ) : ℂ) := by
  unfold chanForm
  rw [show toC (W s) * toC F * Matrix.single i j (1 : ℂ) * toC F *
      (toC (W t))ᴴ = (toC (W s) * toC F) * Matrix.single i j (1 : ℂ) * (toC F * (toC (W t))ᴴ) by
    simp only [Matrix.mul_assoc]]
  rw [trace_mul_single_mul, show (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) =
      (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) * 1 by rw [Matrix.mul_one]]
  rw [trace_mul_single_mul, Matrix.one_mul]
  have e1 : toC F * (toC (W t))ᴴ * (toC (W s) * toC F) = toC (F * (W t)ᵀ * W s * F) := by
    rw [toC_conjTranspose', toC_mul', toC_mul', toC_mul']; simp only [Matrix.mul_assoc]
  have e2 : (1 - toC F * toC F) = toC (1 - F * F) := by rw [toC_sub', toC_one', toC_mul']
  rw [e1, e2, toC_apply, toC_apply]
  split_ifs <;> push_cast <;> ring

/-- `Z_F` entrywise, as a double sum. -/
lemma Zout_apply (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (a a' b b' : κ) :
    Zout W F (a, a') (b, b') = ((((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j,
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W b)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
        if a = b then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0) *
      (((Fintype.card κ : ℝ))⁻¹ * ((F * (W b')ᵀ * W a' * F : Matrix ι ι ℝ) j i) +
        if a' = b' then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0)) :
      ℝ) : ℂ) := by
  unfold Zout tensorSq bell
  simp only [Fintype.sum_prod_type, chan_single]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp only [and_self, if_true]
      ring
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun j' _ => ?_))
    simp [Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dsum (M N : Matrix ι ι ℝ) : ∑ i, ∑ j, M j i * N j i = (M * Nᵀ).trace := by
  simp only [trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma dsum4 (p q r s : ℝ) (M N M' N' : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (p * M j i + q * N j i) * (r * M' j i + s * N' j i) =
      p * r * (M * M'ᵀ).trace + p * s * (M * N'ᵀ).trace + q * r * (N * M'ᵀ).trace +
        q * s * (N * N'ᵀ).trace := by
  rw [← dsum, ← dsum, ← dsum, ← dsum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

end Z

/-! ### `Z_0` for `r = 1` via the four-letter condition -/

section Z0
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k γ : ℕ}

lemma norm_gs_le (s : Br k γ 1) (l : Leg γ 1) : (gs s l).norm ≤ 1 := by
  rw [gs_apply]
  split_ifs
  · unfold Lt letterElt
    split_ifs
    · rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of]
    · rw [FreeGroup.norm_of]
  · simp [FreeGroup.norm_eq_zero.mpr rfl]

lemma brOf_transpose (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ) (g : G k γ 1) :
    ((π g : Matrix ι ι ℝ))ᵀ = (π g⁻¹ : Matrix ι ι ℝ) := by
  rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

lemma Z0_apply (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) (a a' b b' : Br k γ 1) :
    Zout (brOf π) 1 (a, a') (b, b') =
      ((((Fintype.card (Br k γ 1) : ℝ))⁻¹ ^ 2 *
        (if rel (a, a') = rel (b, b') then 1 else 0) : ℝ) : ℂ) := by
  rw [Zout_apply]
  congr 1
  simp only [Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_apply, mul_zero, ite_self,
    add_zero]
  set D := Fintype.card (Br k γ 1)
  have e1 : ∑ i, ∑ j, ((D : ℝ)⁻¹ * ((brOf π b)ᵀ * brOf π a) j i) *
      ((D : ℝ)⁻¹ * ((brOf π b')ᵀ * brOf π a') j i) =
      (D : ℝ)⁻¹ ^ 2 * ((brOf π b)ᵀ * brOf π a * ((brOf π b')ᵀ * brOf π a')ᵀ).trace := by
    rw [← dsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e1]
  have e2 : (brOf π b)ᵀ * brOf π a * ((brOf π b')ᵀ * brOf π a')ᵀ =
      (π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ) := by
    simp only [brOf, transpose_mul, transpose_transpose, brOf_transpose, map_mul,
      Submonoid.coe_mul, Matrix.mul_assoc, inv_inv]
  rw [e2]
  have hnorm : ∀ l, (((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') l).norm ≤ 4 := by
    intro l
    simp only [Pi.mul_apply, Pi.inv_apply]
    have h1 := norm_gs_le b l
    have h2 := norm_gs_le a l
    have h3 := norm_gs_le a' l
    have h4 := norm_gs_le b' l
    calc _ ≤ ((gs b l)⁻¹ * gs a l * (gs a' l)⁻¹).norm + (gs b' l).norm := FreeGroup.norm_mul_le _ _
      _ ≤ ((gs b l)⁻¹ * gs a l).norm + ((gs a' l)⁻¹).norm + (gs b' l).norm := by
          gcongr; exact FreeGroup.norm_mul_le _ _
      _ ≤ ((gs b l)⁻¹).norm + (gs a l).norm + ((gs a' l)⁻¹).norm + (gs b' l).norm := by
          gcongr; exact FreeGroup.norm_mul_le _ _
      _ ≤ 4 := by rw [FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq]; omega
  have h := h62 _ hnorm
  simp only at h
  have hiff : (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = 1 ↔ rel (a, a') = rel (b, b') := by
    unfold rel
    constructor
    · intro hx
      calc gs a * (gs a')⁻¹ = gs b * ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') * (gs b')⁻¹ := by group
        _ = gs b * (gs b')⁻¹ := by rw [hx]; group
    · intro hx
      calc (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = (gs b)⁻¹ * (gs a * (gs a')⁻¹) * gs b' := by group
        _ = 1 := by rw [hx]; group
  unfold ntr at h
  rw [show (Fintype.card ι : ℝ)⁻¹ * ((D : ℝ)⁻¹ ^ 2 *
      ((π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ)).trace) =
      (D : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ)⁻¹ *
      ((π ((gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b') : Matrix ι ι ℝ)).trace) by ring, h]
  by_cases hx : (gs b)⁻¹ * gs a * (gs a')⁻¹ * gs b' = 1
  · rw [if_pos hx, if_pos (hiff.mp hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (hiff.mpr h'))]

end Z0

/-! ### Fibres of the relative product -/

section Count
variable {k γ : ℕ}

/-- The fibre of `rel` through `x`. -/
def fib (x : Br k γ 1 × Br k γ 1) : Finset (Br k γ 1 × Br k γ 1) :=
  Finset.univ.filter (fun y => rel y = rel x)

lemma card_diag : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2)).card =
    Fintype.card (Br k γ 1) := by
  rw [show Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2) =
      Finset.univ.map ⟨fun t => (t, t), fun a b h => (Prod.mk.inj h).1⟩ from ?_]
  · simp
  · ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨y.1, Prod.ext rfl h⟩
    · rintro ⟨t, rfl⟩; rfl

lemma fib_card_D (x : Br k γ 1 × Br k γ 1) (h : x.1 = x.2) :
    (fib x).card = Fintype.card (Br k γ 1) := by
  have hx : rel x = 1 := (rel_eq_one_iff x.1 x.2).mpr h
  have : fib x = Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2) := by
    ext y
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, hx]
    exact rel_eq_one_iff y.1 y.2
  rw [this, card_diag]

lemma fib_card_O (x : Br k γ 1 × Br k γ 1) (h : al x.1 ≠ al x.2) : (fib x).card = 2 := by
  have : fib x = {x, (invB x.2, invB x.1)} := by
    ext y
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have := rel_eq_iff_O h y.1 y.2
    constructor
    · intro hy
      rcases this.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext h1 h2
      · right; exact Prod.ext h1 h2
    · rintro (rfl | rfl)
      · rfl
      · exact this.mpr (Or.inr ⟨rfl, rfl⟩)
  rw [this, Finset.card_insert_of_notMem, Finset.card_singleton]
  intro hx
  rw [Finset.mem_singleton] at hx
  apply h
  have := congrArg (fun y => al y.1) hx
  simp only [al_invB] at this
  exact this

lemma fib_card_P (x : Br k γ 1 × Br k γ 1) (h : al x.1 = al x.2) (hne : x.1 ≠ x.2) :
    (fib x).card = 1 := by
  have : fib x = {x} := by
    ext y
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have := rel_eq_iff_P h hne y.1 y.2
    constructor
    · intro hy; obtain ⟨h1, h2⟩ := this.mp hy; exact Prod.ext h1 h2
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]

lemma card_Br : Fintype.card (Br k γ 1) = 2 * γ * k := by
  simp only [Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_prod, Fintype.card_bool]
  ring

lemma card_al (a : Fin γ) : (Finset.univ.filter (fun t : Br k γ 1 => al t = a)).card = 2 * k := by
  rw [Finset.card_filter]
  have e := Equiv.sum_comp (Equiv.funUnique (Fin 1) (Letter k γ)).symm
    (fun t : Br k γ 1 => if al t = a then 1 else 0)
  rw [← e]
  have hal : ∀ u : Letter k γ, al ((Equiv.funUnique (Fin 1) (Letter k γ)).symm u) = u.1 :=
    fun u => rfl
  simp only [hal]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Fintype.card_prod]; ring
  · intro b _ hb; simp [hb]
  · simp

lemma card_sameal : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 = al y.2)).card =
    Fintype.card (Br k γ 1) * (2 * k) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have : ∀ s : Br k γ 1, ∑ t : Br k γ 1, (if al s = al t then 1 else 0) = 2 * k := by
    intro s
    rw [← Finset.card_filter, ← card_al (al s)]
    congr 1; ext t; simp [eq_comm]
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma card_O : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 ≠ al y.2)).card =
    Fintype.card (Br k γ 1) * Fintype.card (Br k γ 1) - Fintype.card (Br k γ 1) * (2 * k) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Br k γ 1 × Br k γ 1)))
    (fun y => al y.1 = al y.2)
  rw [card_sameal, Finset.card_univ, Fintype.card_prod] at h
  show (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => ¬ al y.1 = al y.2)).card = _
  omega

lemma card_P : (Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 =>
    al y.1 = al y.2 ∧ y.1 ≠ y.2)).card =
    Fintype.card (Br k γ 1) * (2 * k) - Fintype.card (Br k γ 1) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 = al y.2))
    (fun y => y.1 ≠ y.2)
  rw [card_sameal, Finset.filter_filter, Finset.filter_filter] at h
  have e : Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => al y.1 = al y.2 ∧ ¬ y.1 ≠ y.2) =
      Finset.univ.filter (fun y : Br k γ 1 × Br k γ 1 => y.1 = y.2) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h], h⟩
  rw [e, card_diag] at h
  omega

end Count

/-! ### Spectral bookkeeping -/

section Spec
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma eig_multiset_of_charpoly {A : Matrix X X ℂ} (hA : A.IsHermitian) (d : X → ℝ)
    (h : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have h1 := hA.charpoly_eq
  have e1 := Polynomial.roots_multiset_prod_X_sub_C
    (Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val)
  have e2 := Polynomial.roots_multiset_prod_X_sub_C
    (Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val)
  have h3 : Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [← e1, ← e2]
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    have k1 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ))
        Finset.univ.val).prod = A.charpoly := by rw [h1]; rfl
    have k2 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))
        Finset.univ.val).prod = A.charpoly := by rw [h]; rfl
    rw [k1, k2]
  have h4 := congrArg (Multiset.map Complex.re) h3
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h4
  exact h4

lemma eig_multiset_reindex {A : Matrix X X ℂ} (hA : A.IsHermitian) (e : X ≃ Y)
    (hB : (Matrix.reindex e e A).IsHermitian) :
    Multiset.map hB.eigenvalues Finset.univ.val = Multiset.map hA.eigenvalues Finset.univ.val := by
  have h := hA.charpoly_eq
  have h2 : (Matrix.reindex e e A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues (e.symm i) : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_reindex, h]
    exact (Equiv.prod_comp e.symm (fun i => Polynomial.X - Polynomial.C
      ((hA.eigenvalues i : ℝ) : ℂ))).symm
  rw [eig_multiset_of_charpoly hB _ h2]
  rw [show (fun i => hA.eigenvalues (e.symm i)) = hA.eigenvalues ∘ e.symm from rfl,
    ← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma exists_perm_of_map_eq {n : ℕ} (f g : Fin n → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin n ≃ Fin n, f = g ∘ e := by
  have h1 : List.Perm (List.ofFn f) (List.ofFn g) := by
    rw [Fin.univ_val_map, Fin.univ_val_map] at h
    exact Multiset.coe_eq_coe.mp h
  have hf := Tuple.monotone_sort f
  have hg := Tuple.monotone_sort g
  have hperm : List.Perm (List.ofFn (f ∘ Tuple.sort f)) (List.ofFn (g ∘ Tuple.sort g)) :=
    ((Tuple.sort f).ofFn_comp_perm f).trans (h1.trans ((Tuple.sort g).ofFn_comp_perm g).symm)
  have heq : f ∘ Tuple.sort f = g ∘ Tuple.sort g :=
    List.ofFn_injective (hperm.eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise)
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), ?_⟩
  funext i
  have := congrFun heq ((Tuple.sort f).symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact this

end Spec

/-! ### The characteristic polynomial of `Z_0` -/

section CP
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k γ : ℕ}

/-- The image of `rel`. -/
noncomputable def Im (k γ : ℕ) : Finset (G k γ 1) := Finset.univ.image (rel (k := k) (γ := γ))

/-- The fibre of `rel` over `g`. -/
def fibG (g : G k γ 1) : Finset (Br k γ 1 × Br k γ 1) := Finset.univ.filter (fun x => rel x = g)

/-- The incidence matrix (scaled). -/
noncomputable def Cm (k γ : ℕ) : Matrix (Im k γ) (Br k γ 1 × Br k γ 1) ℝ :=
  fun g x => ((Fintype.card (Br k γ 1) : ℝ))⁻¹ * (if rel x = g.1 then 1 else 0)

lemma Z0_toC (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) :
    Zout (brOf π) 1 = toC ((Cm k γ)ᵀ * Cm k γ) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [Z0_apply π h62]
  simp only [toC, Matrix.map_apply, mul_apply, transpose_apply, Cm]
  congr 1
  rw [Finset.sum_coe_sort (Im k γ) (fun g => ((Fintype.card (Br k γ 1) : ℝ))⁻¹ *
    (if rel (a, a') = g then 1 else 0) * (((Fintype.card (Br k γ 1) : ℝ))⁻¹ *
    (if rel (b, b') = g then 1 else 0)))]
  have hmem : rel (a, a') ∈ Im k γ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Finset.sum_eq_single_of_mem (rel (a, a')) hmem]
  · rw [if_pos rfl]
    by_cases h : rel (a, a') = rel (b, b')
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  · intro g _ hg
    simp [Ne.symm hg]

lemma CCt : Cm k γ * (Cm k γ)ᵀ = diagonal (fun g : Im k γ =>
    ((Fintype.card (Br k γ 1) : ℝ))⁻¹ ^ 2 * ((fibG g.1).card : ℝ)) := by
  ext g g'
  simp only [mul_apply, transpose_apply, Cm, diagonal_apply]
  by_cases hgg : g = g'
  · subst hgg
    rw [if_pos rfl, fibG, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> ring
  · rw [if_neg hgg]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have : ¬ (rel x = g.1 ∧ rel x = g'.1) := by
      rintro ⟨h1, h2⟩; exact hgg (Subtype.ext (h1.symm.trans h2))
    split_ifs <;> simp_all

lemma fibG_rel (x : Br k γ 1 × Br k γ 1) : fibG (rel x) = fib x := rfl

lemma fib_card_cases (x : Br k γ 1 × Br k γ 1) :
    (x.1 = x.2 ∧ (fib x).card = Fintype.card (Br k γ 1)) ∨
    (al x.1 ≠ al x.2 ∧ (fib x).card = 2) ∨
    (al x.1 = al x.2 ∧ x.1 ≠ x.2 ∧ (fib x).card = 1) := by
  by_cases h1 : x.1 = x.2
  · left; exact ⟨h1, fib_card_D x h1⟩
  · by_cases h2 : al x.1 = al x.2
    · right; right; exact ⟨h2, h1, fib_card_P x h2 h1⟩
    · right; left; exact ⟨h2, fib_card_O x h2⟩

lemma sum_fib (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ g ∈ (Im k γ).filter (fun g => Q (fibG g).card), (fibG g).card =
      (Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => Q (fib x).card)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := rel)
    (t := (Im k γ).filter (fun g => Q (fibG g).card))]
  · refine Finset.sum_congr rfl (fun g hg => ?_)
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fibG]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rw [Finset.mem_filter] at hg
      rw [← fibG_rel, h]; exact hg.2
    · intro h; exact h.2
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [fibG_rel]; exact hx⟩

lemma filter_fib_K (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => (fib x).card = Fintype.card (Br k γ 1)) =
      Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => x.1 = x.2) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fib_card_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨fun _ => h1, fun _ => h2⟩
  · rw [h2]; constructor
    · intro h; omega
    · intro h; rw [h] at h1; exact absurd rfl h1
  · rw [h3]; constructor
    · intro h; omega
    · intro h; exact absurd h h2

lemma filter_fib_2 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => (fib x).card = 2) =
      Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => al x.1 ≠ al x.2) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fib_card_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2]; constructor
    · intro h; omega
    · intro h; rw [h1] at h; exact absurd rfl h
  · exact ⟨fun _ => h1, fun _ => h2⟩
  · rw [h3]; constructor
    · intro h; omega
    · intro h; exact absurd h1 h

lemma filter_fib_1 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => (fib x).card = 1) =
      Finset.univ.filter (fun x : Br k γ 1 × Br k γ 1 => al x.1 = al x.2 ∧ x.1 ≠ x.2) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fib_card_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2]; constructor
    · intro h; omega
    · intro h; exact absurd h1 h.2
  · rw [h2]; constructor
    · intro h; omega
    · intro h; exact absurd h.1 h1
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => h3⟩

lemma Im_cases (g : G k γ 1) (hg : g ∈ Im k γ) :
    (fibG g).card = Fintype.card (Br k γ 1) ∨ (fibG g).card = 2 ∨ (fibG g).card = 1 := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hg
  rw [fibG_rel]
  rcases fib_card_cases x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · left; exact h
  · right; left; exact h
  · right; right; exact h

lemma count_K (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => (fibG g).card = Fintype.card (Br k γ 1))).card = 1 := by
  have h := sum_fib (k := k) (γ := γ) (fun v => v = Fintype.card (Br k γ 1))
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, filter_fib_K hK, card_diag] at h
  have hpos : 0 < Fintype.card (Br k γ 1) := by omega
  exact (Nat.mul_eq_right hpos.ne').mp h

lemma count_2 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => (fibG g).card = 2)).card * 2 =
      Fintype.card (Br k γ 1) * Fintype.card (Br k γ 1) - Fintype.card (Br k γ 1) * (2 * k) := by
  have h := sum_fib (k := k) (γ := γ) (fun v => v = 2)
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, filter_fib_2 hK, card_O] at h
  exact h

lemma count_1 (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => (fibG g).card = 1)).card =
      Fintype.card (Br k γ 1) * (2 * k) - Fintype.card (Br k γ 1) := by
  have h := sum_fib (k := k) (γ := γ) (fun v => v = 1)
  rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2), Finset.sum_const,
    smul_eq_mul, mul_one, filter_fib_1 hK, card_P] at h
  exact h

lemma Im_split (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ((Im k γ).filter (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))).filter
        (fun g => (fibG g).card = 2) = (Im k γ).filter (fun g => (fibG g).card = 2) ∧
    ((Im k γ).filter (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))).filter
        (fun g => ¬ (fibG g).card = 2) = (Im k γ).filter (fun g => (fibG g).card = 1) := by
  constructor
  · ext g
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  · ext g
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Im_cases g h1 with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · exact ⟨h1, h⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

lemma prod_Im {M : Type*} [CommMonoid M] (P : ℕ → M) (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    ∏ g ∈ Im k γ, P (fibG g).card =
      P (Fintype.card (Br k γ 1)) ^ ((Im k γ).filter
          (fun g => (fibG g).card = Fintype.card (Br k γ 1))).card *
        P 2 ^ ((Im k γ).filter (fun g => (fibG g).card = 2)).card *
        P 1 ^ ((Im k γ).filter (fun g => (fibG g).card = 1)).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Im k γ)
    (fun g => (fibG g).card = Fintype.card (Br k γ 1))]
  rw [← Finset.prod_filter_mul_prod_filter_not ((Im k γ).filter
    (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))) (fun g => (fibG g).card = 2)]
  rw [(Im_split hK).1, (Im_split hK).2, mul_assoc]
  congr 1
  · rw [Finset.prod_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
      Finset.prod_const]
  · congr 1
    · rw [Finset.prod_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
        Finset.prod_const]
    · rw [Finset.prod_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
        Finset.prod_const]

lemma card_Im (hK : 3 ≤ Fintype.card (Br k γ 1)) :
    (Im k γ).card = ((Im k γ).filter
          (fun g => (fibG g).card = Fintype.card (Br k γ 1))).card +
        ((Im k γ).filter (fun g => (fibG g).card = 2)).card +
        ((Im k γ).filter (fun g => (fibG g).card = 1)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Im k γ)
    (fun g => (fibG g).card = Fintype.card (Br k γ 1))
  have h2 := Finset.card_filter_add_card_filter_not (s := (Im k γ).filter
    (fun g => ¬ (fibG g).card = Fintype.card (Br k γ 1))) (fun g => (fibG g).card = 2)
  rw [(Im_split hK).1, (Im_split hK).2] at h2
  omega

lemma prod_vProf {M : Type*} [CommMonoid M] (P : ℝ → M) (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    ∏ i : Fin (Kof k γ * Kof k γ), P (vProf k γ i) =
      P (1 / (Kof k γ : ℝ)) * P (2 / (Kof k γ : ℝ) ^ 2) ^ (2 * (γ - 1) * γ * k ^ 2) *
        P (1 / (Kof k γ : ℝ) ^ 2) ^ (4 * γ * k ^ 2 - 2 * γ * k) *
        P 0 ^ (Kof k γ * Kof k γ - (2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 1)) := by
  set a := 2 * (γ - 1) * γ * k ^ 2 with ha
  set b := 4 * γ * k ^ 2 - 2 * γ * k with hb
  set N := Kof k γ * Kof k γ with hN
  set K : ℝ := ((Kof k γ : ℕ) : ℝ) with hK
  set f : ℕ → M := fun n => P (if n = 0 then 1 / K else if n ≤ a then 2 / K ^ 2
    else if n ≤ a + b then 1 / K ^ 2 else 0) with hf
  have e0 : ∏ i : Fin N, P (vProf k γ i) = ∏ n ∈ Finset.range N, f n := by
    rw [← Fin.prod_univ_eq_prod_range f N]
    rfl
  have hab : a + b + 1 ≤ N := by
    obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [ha, hb, hN, Kof]
    have h1 : 2 * (g + 2) * (k' + 1) ≤ 4 * (g + 2) * (k' + 1) ^ 2 := by
      calc 2 * (g + 2) * (k' + 1) = 2 * (g + 2) * (k' + 1) * 1 := by ring
        _ ≤ 2 * (g + 2) * (k' + 1) * (2 * (k' + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (g + 2) * (k' + 1) ^ 2 := by ring
    have h2 : (g + 2 - 1) = g + 1 := by omega
    rw [h2]
    zify [h1]
    have h3 : (0 : ℤ) ≤ (g + 1) * (g + 2) * (k' + 1) ^ 2 := by positivity
    have h4 : (1 : ℤ) ≤ (g + 2) * (k' + 1) := by nlinarith
    nlinarith
  rw [e0, ← Finset.prod_range_mul_prod_Ico f (show 1 ≤ N by omega),
    ← Finset.prod_Ico_consecutive f (show 1 ≤ a + 1 by omega) (show a + 1 ≤ N by omega),
    ← Finset.prod_Ico_consecutive f (show a + 1 ≤ a + b + 1 by omega) hab]
  have p1 : ∏ n ∈ Finset.range 1, f n = P (1 / K) := by simp [hf]
  have p2 : ∏ n ∈ Finset.Ico 1 (a + 1), f n = P (2 / K ^ 2) ^ a := by
    rw [Finset.prod_congr rfl (g := fun _ => P (2 / K ^ 2)), Finset.prod_const, Nat.card_Ico]
    · congr 1
    · intro n hn
      rw [Finset.mem_Ico] at hn
      simp only [hf]
      rw [if_neg (by omega), if_pos (by omega)]
  have p3 : ∏ n ∈ Finset.Ico (a + 1) (a + b + 1), f n = P (1 / K ^ 2) ^ b := by
    rw [Finset.prod_congr rfl (g := fun _ => P (1 / K ^ 2)), Finset.prod_const, Nat.card_Ico]
    · congr 1; omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      simp only [hf]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have p4 : ∏ n ∈ Finset.Ico (a + b + 1) N, f n = P 0 ^ (N - (a + b + 1)) := by
    rw [Finset.prod_congr rfl (g := fun _ => P 0), Finset.prod_const, Nat.card_Ico]
    intro n hn
    rw [Finset.mem_Ico] at hn
    simp only [hf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [p1, p2, p3, p4]
  simp only [mul_assoc]
  rfl

lemma arith_n2 (hk : 1 ≤ k) (hγ : 2 ≤ γ) (n : ℕ)
    (h : n * 2 = (2 * γ * k) * (2 * γ * k) - (2 * γ * k) * (2 * k)) :
    n = 2 * (γ - 1) * γ * k ^ 2 := by
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
  have e : (2 * (g + 2) * k) * (2 * (g + 2) * k) - (2 * (g + 2) * k) * (2 * k) =
      2 * (2 * (g + 2 - 1) * (g + 2) * k ^ 2) := by
    have h2 : g + 2 - 1 = g + 1 := by omega
    rw [h2]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e] at h
  omega

lemma arith_n3 (hk : 1 ≤ k) (hγ : 2 ≤ γ) (n : ℕ)
    (h : n = (2 * γ * k) * (2 * k) - 2 * γ * k) : n = 4 * γ * k ^ 2 - 2 * γ * k := by
  rw [h]
  congr 1
  ring

lemma arith_hab (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 1 ≤ Kof k γ * Kof k γ := by
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Kof]
  have h1 : 2 * (g + 2) * (k' + 1) ≤ 4 * (g + 2) * (k' + 1) ^ 2 := by
    calc 2 * (g + 2) * (k' + 1) = 2 * (g + 2) * (k' + 1) * 1 := by ring
      _ ≤ 2 * (g + 2) * (k' + 1) * (2 * (k' + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (g + 2) * (k' + 1) ^ 2 := by ring
  have h2 : (g + 2 - 1) = g + 1 := by omega
  rw [h2]
  zify [h1]
  have h3 : (0 : ℤ) ≤ (g + 1) * (g + 2) * (k' + 1) ^ 2 := by positivity
  have h4 : (1 : ℤ) ≤ (g + 2) * (k' + 1) := by nlinarith
  nlinarith

/-- The characteristic polynomial of `Z_0` is that of `diag(v_{γ,K})`. -/
lemma charpoly_Z0 (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ))) (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    (Zout (brOf π) 1).charpoly = ∏ i : Fin (Kof k γ * Kof k γ),
      (Polynomial.X - Polynomial.C ((vProf k γ i : ℝ) : ℂ)) := by
  classical
  set K' := Fintype.card (Br k γ 1) with hK'
  have hK'v : K' = 2 * γ * k := card_Br
  have hK3 : 3 ≤ K' := by rw [hK'v]; nlinarith
  have hKof : Kof k γ = K' := by rw [hK'v]; rfl
  set Q : ℝ → Polynomial ℂ := fun v => Polynomial.X - Polynomial.C ((v : ℝ) : ℂ) with hQ
  have hcomm := Matrix.charpoly_mul_comm' (toC (Cm k γ)ᵀ) (toC (Cm k γ))
  have h1 : toC ((Cm k γ)ᵀ * Cm k γ) = toC (Cm k γ)ᵀ * toC (Cm k γ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : toC (Cm k γ) * toC (Cm k γ)ᵀ = diagonal (fun g : Im k γ =>
      ((((K' : ℝ))⁻¹ ^ 2 * ((fibG g.1).card : ℝ) : ℝ) : ℂ)) := by
    have h2' : toC (Cm k γ) * toC (Cm k γ)ᵀ = toC (Cm k γ * (Cm k γ)ᵀ) :=
      (Matrix.map_mul (f := Complex.ofRealHom)).symm
    rw [h2']
    show (Cm k γ * (Cm k γ)ᵀ).map Complex.ofRealHom = _
    rw [CCt, Matrix.diagonal_map (by simp)]
    rfl
  have h3 : (toC (Cm k γ) * toC (Cm k γ)ᵀ).charpoly =
      ∏ g ∈ Im k γ, Q (((K' : ℝ))⁻¹ ^ 2 * ((fibG g).card : ℝ)) := by
    rw [h2, charpoly_diagonal]
    exact Finset.prod_coe_sort (Im k γ) (fun g => Q (((K' : ℝ))⁻¹ ^ 2 * ((fibG g).card : ℝ)))
  rw [h3, prod_Im (fun v : ℕ => Q (((K' : ℝ))⁻¹ ^ 2 * (v : ℝ))) hK3, count_K hK3] at hcomm
  rw [Z0_toC π h62, h1, prod_vProf Q hk hγ]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card (Im k γ)) Polynomial.X_ne_zero)
  rw [hcomm]
  have hn2 := arith_n2 hk hγ ((Im k γ).filter (fun g => (fibG g).card = 2)).card
    (by rw [count_2 hK3, card_Br])
  have hn3 := arith_n3 hk hγ ((Im k γ).filter (fun g => (fibG g).card = 1)).card
    (by rw [count_1 hK3, card_Br])
  have hIm : Fintype.card (Im k γ) = 1 + 2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) := by
    rw [Fintype.card_coe, card_Im hK3, count_K hK3, hn2, hn3]
  have hX : Fintype.card (Br k γ 1 × Br k γ 1) = Kof k γ * Kof k γ := by
    rw [Fintype.card_prod, hKof]
  have hab := arith_hab hk hγ
  rw [hn2, hn3, hIm, hX]
  have hQ0 : Q 0 = Polynomial.X := by simp [hQ]
  have hQK : Q (((K' : ℝ))⁻¹ ^ 2 * ((K' : ℕ) : ℝ)) = Q (1 / (Kof k γ : ℝ)) := by
    congr 1
    rw [hKof]
    have : (K' : ℝ) ≠ 0 := by exact_mod_cast (show K' ≠ 0 by omega)
    field_simp
  have hQ2 : Q (((K' : ℝ))⁻¹ ^ 2 * ((2 : ℕ) : ℝ)) = Q (2 / (Kof k γ : ℝ) ^ 2) := by
    congr 1; rw [hKof]; push_cast; ring
  have hQ1 : Q (((K' : ℝ))⁻¹ ^ 2 * ((1 : ℕ) : ℝ)) = Q (1 / (Kof k γ : ℝ) ^ 2) := by
    congr 1; rw [hKof]; push_cast; ring
  rw [hQK, hQ2, hQ1, hQ0, pow_one]
  set A := 2 * (γ - 1) * γ * k ^ 2
  set B := 4 * γ * k ^ 2 - 2 * γ * k
  set N := Kof k γ * Kof k γ
  have hN : N = (1 + A + B) + (N - (A + B + 1)) := by omega
  conv_lhs => rw [hN, pow_add]
  ring

end CP

/-! ### `Z_F` is a state -/

section State
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma sum4_comm {α β γ' δ : Type*} [Fintype α] [Fintype β] [Fintype γ'] [Fintype δ]
    (f : α → β → γ' → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- Kraus coefficients of `Φ_F`. -/
def phi (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) {r : ℕ} (v : Fin r → ι → ℝ) :
    (ι ⊕ (Fin r × κ)) → κ → ι → ℝ
  | Sum.inl p => fun s i => (W s * F) p i
  | Sum.inr qc => fun s i => if s = qc.2 then v qc.1 i else 0

lemma phi_sum (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) {r : ℕ}
    (v : Fin r → ι → ℝ) (hv : 1 - F * F = ∑ q, vecMulVec (v q) (v q)) (s t : κ) (i j : ι) :
    ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) + (if s = t then (1 - F * F : Matrix ι ι ℝ) j i
      else 0) = ∑ m, phi W F v m s i * phi W F v m t j := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [phi]
  congr 1
  · have : (F * (W t)ᵀ * W s * F) j i = ((W t * F)ᵀ * (W s * F)) j i := by
      rw [transpose_mul, hFs]; simp only [Matrix.mul_assoc]
    rw [this, mul_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [transpose_apply, mul_comm]
  · rw [hv]
    simp only [Matrix.sum_apply, vecMulVec_apply]
    split_ifs with hst
    · subst hst
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_eq_single s]
      · simp [mul_comm]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · symm
      refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun c _ => ?_))
      by_cases h1 : s = c
      · subst h1; simp [hst, show ¬ t = s from fun h => hst h.symm]
      · simp [h1]

/-- The Gram factor of `Z_F`. -/
def Bz (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) {r : ℕ} (v : Fin r → ι → ℝ) :
    Matrix ((ι ⊕ (Fin r × κ)) × (ι ⊕ (Fin r × κ))) (κ × κ) ℝ :=
  fun mm x => ∑ i, phi W F v mm.1 x.1 i * phi W F v mm.2 x.2 i

lemma Zout_gram (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) {r : ℕ}
    (v : Fin r → ι → ℝ) (hv : 1 - F * F = ∑ q, vecMulVec (v q) (v q)) :
    Zout W F = toC ((((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2) •
      ((Bz W F v)ᵀ * Bz W F v)) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  have hR : (toC ((((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2) •
      ((Bz W F v)ᵀ * Bz W F v))) (a, a') (b, b') =
      (((((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2) *
        ∑ mm, Bz W F v mm (a, a') * Bz W F v mm (b, b') : ℝ) : ℂ) := by
    simp only [toC, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, transpose_apply]
  rw [Zout_apply, hR]
  congr 1
  simp only [Bz]
  have hfac : ∀ s t : κ, ∀ i j : ι, (((Fintype.card κ : ℝ))⁻¹ *
      ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) +
      if s = t then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0) =
      ((Fintype.card κ : ℝ))⁻¹ * ∑ m, phi W F v m s i * phi W F v m t j := by
    intro s t i j
    rw [← phi_sum W F hFs v hv s t i j]
    split_ifs <;> ring
  simp only [hfac]
  have key : ∑ i, ∑ j, (∑ m, phi W F v m a i * phi W F v m b j) *
      (∑ m', phi W F v m' a' i * phi W F v m' b' j) =
      ∑ mm : (ι ⊕ (Fin r × κ)) × (ι ⊕ (Fin r × κ)),
        (∑ i, phi W F v mm.1 a i * phi W F v mm.2 a' i) *
        (∑ j, phi W F v mm.1 b j * phi W F v mm.2 b' j) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul_sum]
    rw [sum4_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ =>
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))))
  rw [show (∑ i, ∑ j, (((Fintype.card κ : ℝ))⁻¹ * ∑ m, phi W F v m a i * phi W F v m b j) *
      (((Fintype.card κ : ℝ))⁻¹ * ∑ m', phi W F v m' a' i * phi W F v m' b' j)) =
      (((Fintype.card κ : ℝ))⁻¹) ^ 2 * ∑ i, ∑ j, (∑ m, phi W F v m a i * phi W F v m b j) *
      (∑ m', phi W F v m' a' i * phi W F v m' b' j) by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [← Finset.mul_sum]
    ring, key]
  ring

lemma Zout_trace (W : κ → Matrix ι ι ℝ) (hW : ∀ s, (W s)ᵀ * W s = 1) (F : Matrix ι ι ℝ)
    [Nonempty ι] [Nonempty κ] : (Zout W F).trace = 1 := by
  have hdiag : ∀ i j : ι, ∑ a : κ, (((Fintype.card κ : ℝ))⁻¹ *
      ((F * (W a)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
      ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i)) =
      if j = i then 1 else 0 := by
    intro i j
    have e : ∀ a : κ, (F * (W a)ᵀ * W a * F : Matrix ι ι ℝ) = F * F := by
      intro a; rw [Matrix.mul_assoc F, hW a, Matrix.mul_one]
    simp only [e, ← mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul, ← Matrix.add_apply, add_sub_cancel,
      one_apply]
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  simp only [Matrix.diag, Zout_apply]
  rw [← Complex.ofReal_one]
  simp only [← Complex.ofReal_sum]
  congr 1
  simp only [if_true]
  set Φ : κ → ι → ι → ℝ := fun a i j => ((Fintype.card κ : ℝ))⁻¹ *
      ((F * (W a)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
      ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) with hΦ
  have e1 : ∑ a, ∑ a', ((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j, Φ a i j * Φ a' i j =
      ((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j, (∑ a, Φ a i j) * (∑ a', Φ a' i j) := by
    rw [show (∑ a, ∑ a', ((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j, Φ a i j * Φ a' i j) =
        ∑ a, ∑ a', ∑ i, ∑ j, ((Fintype.card ι : ℝ))⁻¹ * (Φ a i j * Φ a' i j) by
      simp only [Finset.mul_sum]]
    rw [sum4_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  rw [e1]
  have hd : ∀ i j, ∑ a, Φ a i j = if j = i then 1 else 0 := fun i j => hdiag i j
  simp only [hd]
  have e2 : ∑ i : ι, ∑ j : ι, (if j = i then (1 : ℝ) else 0) * (if j = i then 1 else 0) =
      Fintype.card ι := by
    simp only [mul_ite, mul_one, mul_zero, ite_self]
    simp [Finset.sum_ite_eq']
  rw [e2]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [DecidableEq κ] in
lemma one_sub_sq_posSemidef (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef)
    (hF1 : (1 - F).PosSemidef) : (1 - F * F).PosSemidef := by
  have hFh : Fᴴ = F := by rw [conjTranspose_eq_transpose_of_trivial, hFs]
  have h1h : (1 - F)ᴴ = 1 - F := by rw [conjTranspose_sub, conjTranspose_one, hFh]
  have h1 : ((1 - F)ᴴ * F * (1 - F)).PosSemidef := hF0.conjTranspose_mul_mul_same (1 - F)
  have h2 : (Fᴴ * (1 - F) * F).PosSemidef := hF1.conjTranspose_mul_mul_same F
  rw [hFh] at h2; rw [h1h] at h1
  have : 1 - F * F = (1 - F) + ((1 - F) * F * (1 - F) + F * (1 - F) * F) := by noncomm_ring
  rw [this]
  exact hF1.add (h1.add h2)

lemma toC_posSemidef' {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) : (toC A).PosSemidef := by
  obtain ⟨k, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have : toC A = ∑ j, vecMulVec (fun i => ((w j i : ℝ) : ℂ))
      (star (fun i => ((w j i : ℝ) : ℂ))) := by
    rw [hw]; ext i i'
    simp [toC, vecMulVec_apply, Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ (fun j _ => posSemidef_vecMulVec_self_star _)

lemma posSemidef_transpose_mul_self' {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (B : Matrix m p ℝ) : (Bᵀ * B).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self B
  rwa [conjTranspose_eq_transpose_of_trivial] at this


lemma Zout_state (W : κ → Matrix ι ι ℝ) (hW : ∀ s, (W s)ᵀ * W s = 1) (F : Matrix ι ι ℝ)
    (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef) [Nonempty ι] [Nonempty κ] :
    IsState (Zout W F) := by
  have hE := one_sub_sq_posSemidef F hFs hF0 hF1
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hE
  have hv' : 1 - F * F = ∑ q, vecMulVec (v q) (v q) := by simpa using hv
  refine ⟨?_, Zout_trace W hW F⟩
  rw [Zout_gram W F hFs v hv']
  apply toC_posSemidef'
  exact (posSemidef_transpose_mul_self' _).smul (by positivity)

end State

/-! ### Reindexing -/

lemma spec_eq {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} (hA : A.IsHermitian) :
    spec A = hA.eigenvalues := by
  unfold spec; rw [dif_pos hA]

section Reindex
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma isState_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (h : IsState M) :
    IsState (Matrix.reindex e e M) := by
  refine ⟨(Matrix.posSemidef_submatrix_equiv e.symm).mpr h.1, ?_⟩
  rw [← h.2]
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x => M x x)

lemma eig_congr {A B : Matrix X X ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues := by
  subst hAB; rfl

lemma traceNorm_reindex (e : X ≃ Y) (A : Matrix X X ℂ) :
    traceNorm (Matrix.reindex e e A) = traceNorm A := by
  have hmat : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ * A) := by
    simp only [Matrix.reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have hB : (Matrix.reindex e e (Aᴴ * A)).IsHermitian := by
    rw [← hmat]; exact isHermitian_conjTranspose_mul_self _
  have h1 : sqSing (Matrix.reindex e e A) = hB.eigenvalues :=
    eig_congr hmat (isHermitian_conjTranspose_mul_self _) hB
  have h2 := eig_multiset_reindex (isHermitian_conjTranspose_mul_self A) e hB
  unfold traceNorm
  rw [h1]
  have e1 : ∑ j, Real.sqrt (hB.eigenvalues j) =
      (Multiset.map Real.sqrt (Multiset.map hB.eigenvalues Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  have e2 : ∑ j, Real.sqrt (sqSing A j) =
      (Multiset.map Real.sqrt (Multiset.map (sqSing A) Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, h2]
  rfl

lemma spec_multiset_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    Multiset.map (spec (Matrix.reindex e e M)) Finset.univ.val =
      Multiset.map (spec M) Finset.univ.val := by
  have hB : (Matrix.reindex e e M).IsHermitian := by
    simp only [Matrix.reindex_apply]; exact hM.submatrix e.symm
  rw [spec_eq hB, spec_eq hM]
  exact eig_multiset_reindex hM e hB

lemma renyi1_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    renyi ((1 : ℝ) : WithTop ℝ) (Matrix.reindex e e M) = renyi ((1 : ℝ) : WithTop ℝ) M := by
  have h := spec_multiset_reindex e hM
  show (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (spec (Matrix.reindex e e M) i)
      else (1 - 1)⁻¹ * Real.log (∑ i, spec (Matrix.reindex e e M) i ^ (1 : ℝ))) =
    (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (spec M i)
      else (1 - 1)⁻¹ * Real.log (∑ i, spec M i ^ (1 : ℝ)))
  rw [if_pos rfl, if_pos rfl]
  have e1 : ∑ i, Real.negMulLog (spec (Matrix.reindex e e M) i) =
      (Multiset.map Real.negMulLog (Multiset.map (spec (Matrix.reindex e e M))
        Finset.univ.val)).sum := by rw [Multiset.map_map]; rfl
  have e2 : ∑ i, Real.negMulLog (spec M i) =
      (Multiset.map Real.negMulLog (Multiset.map (spec M) Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, h]

end Reindex

section Misc
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma topSum_perm (y : ι → ℝ) (e : ι ≃ ι) (j : ℕ) : topSum (y ∘ e) j = topSum y j := by
  unfold topSum
  congr 1
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map e.toEmbedding, by simpa using hs, ?_⟩
    simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.map e.symm.toEmbedding, by simpa using ht, ?_⟩
    simp

end Misc

section VP
variable {k γ : ℕ}

lemma step_antitone (A B C : ℝ) (hAB : B ≤ A) (hBC : C ≤ B) (hC : 0 ≤ C) (a b n m : ℕ)
    (h : n ≤ m) :
    (if m = 0 then A else if m ≤ a then B else if m ≤ a + b then C else 0) ≤
      (if n = 0 then A else if n ≤ a then B else if n ≤ a + b then C else 0) := by
  split_ifs <;> first | linarith | omega

lemma arith_last (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    2 * (γ - 1) * γ * k ^ 2 + (4 * γ * k ^ 2 - 2 * γ * k) + 2 ≤ Kof k γ * Kof k γ := by
  obtain ⟨g, rfl⟩ : ∃ g, γ = g + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Kof]
  have h1 : 2 * (g + 2) * (k' + 1) ≤ 4 * (g + 2) * (k' + 1) ^ 2 := by
    calc 2 * (g + 2) * (k' + 1) = 2 * (g + 2) * (k' + 1) * 1 := by ring
      _ ≤ 2 * (g + 2) * (k' + 1) * (2 * (k' + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (g + 2) * (k' + 1) ^ 2 := by ring
  have h2 : (g + 2 - 1) = g + 1 := by omega
  rw [h2]
  zify [h1]
  have h3 : (0 : ℤ) ≤ (g + 1) * (g + 2) * (k' + 1) ^ 2 := by positivity
  have h4 : (2 : ℤ) ≤ (g + 2) * (k' + 1) := by nlinarith
  nlinarith

lemma Kof_ge (hk : 1 ≤ k) (hγ : 2 ≤ γ) : (4 : ℝ) ≤ (Kof k γ : ℝ) := by
  unfold Kof
  have : 4 ≤ 2 * γ * k := by nlinarith
  exact_mod_cast this

lemma vProf_antitone (hk : 1 ≤ k) (hγ : 2 ≤ γ) : Antitone (vProf k γ) := by
  intro i j hij
  have hK := Kof_ge hk hγ
  have hKpos : (0 : ℝ) < Kof k γ := by linarith
  unfold vProf
  apply step_antitone
  · rw [div_le_div_iff₀ (by positivity) hKpos]; nlinarith
  · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · positivity
  · exact hij

lemma vProf_nonneg (i : Fin (Kof k γ * Kof k γ)) : 0 ≤ vProf k γ i := by
  unfold vProf
  split_ifs <;> positivity

end VP

end P48

open P48 in
/-- **Proposition 4.8 (A von Neumann certificate)**, arXiv:2610.06533v1, p. 21.
Let `k ≥ 1`, `γ ≥ 2`, `r = 1` (`G = F_k^γ`, `K = 2γk`, `D = K`). Let `π : G → O(n)` be a real
orthogonal representation satisfying (62) and `F ∈ M_n(ℝ)` with `F = Fᵀ`, `0 ⪯ F ⪯ Iₙ`. Suppose
`C ≥ 0` and `0 < δ < K^{−2}` satisfy `‖F T_A F‖ ≤ C‖A‖_HS` for every `A ∈ A_K` and
`(K + 1)τₙ(Iₙ − F²) ≤ δ` (88). With `ε = K²δ`,
`Δ₁(Φ_F; Ωₙ) ≥ ((γ − 1)/γ) log 2 + (log K)/K − 2 log(1 + C²/K) − 2ε log K − h_b(ε)` (89). -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k γ : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ)
    (π : G k γ 1 →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ)))
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ0 : 0 < δ) (hδK : δ < 1 / (Kof k γ : ℝ) ^ 2)
    (h88a : CompressT (brOf π) F C)
    (h88b : ((Kof k γ : ℝ) + 1) * ntr (1 - F * F) ≤ δ) :
    let K : ℝ := Kof k γ
    let ε : ℝ := K ^ 2 * δ
    ((γ : ℝ) - 1) / γ * Real.log 2 + Real.log K / K - 2 * Real.log (1 + C ^ 2 / K)
        - 2 * ε * Real.log K - hb ε ≤ gap (chanForm (brOf π) F) ((1 : ℝ) : WithTop ℝ) := by
  intro K ε
  classical
  -- `ι` is nonempty
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := h62 1 (by intro l; simp [FreeGroup.norm_eq_zero.mpr rfl])
    simp [ntr, Fintype.card_eq_zero] at h1
  have hκ : Nonempty (Br k γ 1) := ⟨fun _ => (⟨0, by omega⟩, ⟨0, by omega⟩, false)⟩
  have hW : ∀ s, brOf π s ∈ Matrix.orthogonalGroup ι ℝ := fun s => (π (gs s)).2
  have hWW : ∀ s, (brOf π s)ᵀ * brOf π s = 1 :=
    fun s => (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp (hW s)
  have hKge := Kof_ge hk hγ
  have hKpos : (0 : ℝ) < K := by show (0 : ℝ) < Kof k γ; linarith
  have hDK : (Fintype.card (Br k γ 1) : ℝ) = K := by
    show (Fintype.card (Br k γ 1) : ℝ) = (Kof k γ : ℝ)
    rw [card_Br]; rfl
  -- Remark 4.2
  have hR := (remark_4_2 k γ 1 hk hγ le_rfl π F hFs hF0 hF1 C hC h88a).2 1 one_pos one_le_two
  rw [hDK] at hR
  -- Lemma 4.4
  have h44 := lemma_4_4 (brOf π) hW F hFs hF0 hF1
  rw [hDK] at h44
  -- reindexing to `Fin (K²)`
  have hcardX : Fintype.card (Br k γ 1 × Br k γ 1) = Kof k γ * Kof k γ := by
    rw [Fintype.card_prod, card_Br]; rfl
  set E := Fintype.equivFinOfCardEq hcardX with hE
  have hρs : IsState (Zout (brOf π) F) := Zout_state (brOf π) hWW F hFs hF0 hF1
  have hσs : IsState (Zout (brOf π) 1) := Zout_state (brOf π) hWW 1 (by simp)
    PosSemidef.one (by simpa using PosSemidef.zero)
  set ρ' := Matrix.reindex E E (Zout (brOf π) F) with hρ'
  set σ' := Matrix.reindex E E (Zout (brOf π) 1) with hσ'
  have hρ'_s := isState_reindex E hρs
  have hσ'_s := isState_reindex E hσs
  have htn : traceNorm (ρ' - σ') = traceNorm (Zout (brOf π) F - Zout (brOf π) 1) := by
    rw [← traceNorm_reindex E]
    congr 1
  -- the spectrum of `σ'`
  have hσh : σ'.IsHermitian := hσ'_s.1.isHermitian
  have hcp : σ'.charpoly = ∏ i : Fin (Kof k γ * Kof k γ),
      (Polynomial.X - Polynomial.C ((vProf k γ i : ℝ) : ℂ)) := by
    rw [hσ', Matrix.charpoly_reindex]
    exact charpoly_Z0 π h62 hk hγ
  have hmulti := eig_multiset_of_charpoly hσh (vProf k γ) hcp
  obtain ⟨e, he⟩ := exists_perm_of_map_eq (spec σ') (vProf k γ) (by rw [spec_eq hσh]; exact hmulti)
  have hmaj : Majorized (vProf k γ) (spec σ') := by
    refine ⟨fun j _ => by rw [he, topSum_perm], ?_⟩
    rw [he]; exact (Equiv.sum_comp e (vProf k γ)).symm
  -- facts on `v_{γ,K}`
  have hsum_spec : ∑ i, spec σ' i = 1 := by
    rw [spec_eq hσh]
    have h := hσh.trace_eq_sum_eigenvalues
    rw [hσ'_s.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at h'
    rw [h']
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp
  have hvsum : ∑ i, vProf k γ i = 1 := by
    rw [← hsum_spec, he]; exact (Equiv.sum_comp e (vProf k γ)).symm
  have hb0 : 0 < Kof k γ * Kof k γ := by
    have : 0 < Kof k γ := by unfold Kof; positivity
    positivity
  have hlast : vProf k γ ⟨Kof k γ * Kof k γ - 1, by omega⟩ = 0 := by
    have hl := arith_last hk hγ
    unfold vProf
    simp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hfirst : 2 / ((Kof k γ * Kof k γ : ℕ) : ℝ) ≤ vProf k γ ⟨0, hb0⟩ := by
    unfold vProf
    simp only [if_true]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hδ' : traceNorm (ρ' - σ') / 2 ≤ δ := by
    rw [htn]; exact h44.trans h88b
  have hδb' : δ < 1 / ((Kof k γ * Kof k γ : ℕ) : ℝ) := by
    push_cast; rw [← sq]; exact hδK
  have h46 := (lemma_4_6 (Kof k γ * Kof k γ) hb0 ρ' σ' hρ'_s hσ'_s (vProf k γ)
    (vProf_antitone hk hγ) vProf_nonneg hvsum hlast hfirst hmaj δ hδ' hδb').2.2.2
  rw [renyi1_reindex E hρs.1.isHermitian, display_66 k γ hk hγ] at h46
  -- assemble
  unfold gap
  have hZ : tensorSq (chanForm (brOf π) F) (bell ι) = Zout (brOf π) F := rfl
  rw [hZ]
  have hlogKK : Real.log (((Kof k γ * Kof k γ : ℕ) : ℝ)) = 2 * Real.log K := by
    push_cast
    rw [Real.log_mul hKpos.ne' hKpos.ne']; ring
  have hεK : ((Kof k γ * Kof k γ : ℕ) : ℝ) * δ = ε := by
    show _ = K ^ 2 * δ
    push_cast; ring
  rw [hlogKK, hεK] at h46
  show ((γ : ℝ) - 1) / γ * Real.log 2 + Real.log K / K - 2 * Real.log (1 + C ^ 2 / K)
      - 2 * ε * Real.log K - hb ε ≤ 2 * Hmin (chanForm (brOf π) F) ((1 : ℝ) : WithTop ℝ) -
        renyi ((1 : ℝ) : WithTop ℝ) (Zout (brOf π) F)
  have hK' : (Kof k γ : ℝ) = K := rfl
  rw [hK'] at h46
  linarith
