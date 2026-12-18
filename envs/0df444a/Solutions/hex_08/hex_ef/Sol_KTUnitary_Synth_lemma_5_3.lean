-- Prove2me | solution 1 for KTUnitary.Synth.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:39:28.269864+00:00
-- url     : https://prove2.me/submissions/75b90e15-0c4d-4b9e-a8c9-4588b9c27d56

import Mathlib
import Definitions.hex_88.hex_5f.Def_KTUnitary_Synth_vecNorm
import Definitions.hex_7b.hex_f9.Def_KTUnitary_Synth_opNorm
import Definitions.hex_69.hex_bd.Def_KTUnitary_Synth_ancPad
import Definitions.hex_f9.hex_89.Def_KTUnitary_Synth_IsExtension

open QAlgorithms.Complexity

open KTUnitary.Synth

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace L53

open Matrix

section NSQ

variable {α β : Type} [Fintype α] [Fintype β]

/-- The squared Euclidean norm. -/
noncomputable def nsq (v : α → ℂ) : ℝ := (star v ⬝ᵥ v).re

lemma nsq_eq (v : α → ℂ) : nsq v = ∑ i, ‖v i‖ ^ 2 := by
  unfold nsq dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply, Pi.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

lemma nsq_nonneg (v : α → ℂ) : 0 ≤ nsq v := by
  rw [nsq_eq]; exact Finset.sum_nonneg (fun i _ => by positivity)

lemma norm_toLp (v : α → ℂ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ = Real.sqrt (nsq v) := by
  rw [EuclideanSpace.norm_eq, nsq_eq]

lemma dot_toLp (x y : α → ℂ) :
    star x ⬝ᵥ y = inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ α) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Cauchy–Schwarz. -/
lemma cs (x y : α → ℂ) : ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  rw [dot_toLp, ← norm_toLp, ← norm_toLp]
  exact norm_inner_le_norm _ _

lemma sqrt_nsq_add (x y : α → ℂ) :
    Real.sqrt (nsq (x + y)) ≤ Real.sqrt (nsq x) + Real.sqrt (nsq y) := by
  rw [← norm_toLp, ← norm_toLp, ← norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

lemma nsq_sub_comm (x y : α → ℂ) : nsq (x - y) = nsq (y - x) := by
  rw [nsq_eq, nsq_eq]; simp [norm_sub_rev]

lemma nsq_neg (x : α → ℂ) : nsq (-x) = nsq x := by
  rw [nsq_eq, nsq_eq]; simp

/-- `⟨v, Mᴴ M v⟩ = ‖M v‖²`. -/
lemma dot_gram (M : Matrix α β ℂ) (v : β → ℂ) :
    star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

variable [DecidableEq α]

lemma nsq_iso [DecidableEq β] (M : Matrix α β ℂ) (hM : Mᴴ * M = 1) (v : β → ℂ) :
    nsq (M *ᵥ v) = nsq v := by
  unfold nsq
  rw [← dot_gram, hM, Matrix.one_mulVec]

/-- Pythagoras for an orthogonal projector. -/
lemma nsq_proj (P : Matrix α α ℂ) (hPH : Pᴴ = P) (hPP : P * P = P) (v : α → ℂ) :
    nsq v = nsq (P *ᵥ v) + nsq (v - P *ᵥ v) := by
  have hcross : star (P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) = 0 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hPH, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, hPP, sub_self, dotProduct_zero]
  have hcross' : star (v - P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
    have : star (v - P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star (star (P *ᵥ v) ⬝ᵥ (v - P *ᵥ v)) := by
      rw [Matrix.star_dotProduct]
    rw [this, hcross, star_zero]
  unfold nsq
  have e : v = P *ᵥ v + (v - P *ᵥ v) := by abel
  conv_lhs => rw [e]
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross, hcross']
  simp only [add_zero, zero_add, Complex.add_re]

lemma nsq_proj_le (P : Matrix α α ℂ) (hPH : Pᴴ = P) (hPP : P * P = P) (v : α → ℂ) :
    nsq (v - P *ᵥ v) ≤ nsq v := by
  have := nsq_proj P hPH hPP v
  have := nsq_nonneg (P *ᵥ v)
  linarith

end NSQ

section More

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma nsq_smul (c : ℝ) (v : α → ℂ) : nsq ((c : ℂ) • v) = c ^ 2 * nsq v := by
  rw [nsq_eq, nsq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [norm_mul, mul_pow]

lemma eq_zero_of_nsq (v : α → ℂ) (hv : nsq v = 0) : v = 0 := by
  rw [nsq_eq] at hv
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hv i (Finset.mem_univ _)
  simpa using this

/-- From unit vectors to all vectors. -/
lemma bound_all (A : Matrix α β ℂ) (δ : ℝ) (h1 : ∀ ψ, nsq ψ = 1 → nsq (A *ᵥ ψ) ≤ δ ^ 2) (v : β → ℂ) :
    nsq (A *ᵥ v) ≤ δ ^ 2 * nsq v := by
  rcases eq_or_lt_of_le (nsq_nonneg v) with h0 | hpos
  · have := eq_zero_of_nsq v h0.symm
    subst this
    simp [nsq]
  · set c : ℝ := (Real.sqrt (nsq v))⁻¹ with hc
    have hs : 0 < Real.sqrt (nsq v) := Real.sqrt_pos.mpr hpos
    have hc2 : c ^ 2 * nsq v = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have := h1 ((c : ℂ) • v) (by rw [nsq_smul, hc2])
    rw [Matrix.mulVec_smul, nsq_smul] at this
    calc nsq (A *ᵥ v) = nsq (A *ᵥ v) * (c ^ 2 * nsq v) := by rw [hc2, mul_one]
      _ = (c ^ 2 * nsq (A *ᵥ v)) * nsq v := by ring
      _ ≤ δ ^ 2 * nsq v := mul_le_mul_of_nonneg_right this (nsq_nonneg v)

/-- The adjoint satisfies the same bound. -/
lemma adj_bound (A : Matrix α β ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (hA : ∀ v, nsq (A *ᵥ v) ≤ δ ^ 2 * nsq v)
    (z : α → ℂ) : nsq (Aᴴ *ᵥ z) ≤ δ ^ 2 * nsq z := by
  set w := Aᴴ *ᵥ z with hw
  have e : nsq w = (star z ⬝ᵥ (A *ᵥ w)).re := by
    unfold nsq
    rw [hw, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
  have h1 : nsq w ≤ Real.sqrt (nsq z) * Real.sqrt (nsq (A *ᵥ w)) := by
    rw [e]
    exact (Complex.re_le_norm _).trans (cs _ _)
  have h2 : Real.sqrt (nsq (A *ᵥ w)) ≤ δ * Real.sqrt (nsq w) := by
    calc Real.sqrt (nsq (A *ᵥ w)) ≤ Real.sqrt (δ ^ 2 * nsq w) := Real.sqrt_le_sqrt (hA w)
      _ = δ * Real.sqrt (nsq w) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]
  set s := Real.sqrt (nsq w)
  set t := Real.sqrt (nsq z)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hss : nsq w = s ^ 2 := (Real.sq_sqrt (nsq_nonneg w)).symm
  have htt : nsq z = t ^ 2 := (Real.sq_sqrt (nsq_nonneg z)).symm
  have h3 : s ^ 2 ≤ t * (δ * s) := by
    rw [← hss]; exact h1.trans (mul_le_mul_of_nonneg_left h2 ht0)
  rw [hss, htt]
  have h4 : s ≤ δ * t := by
    by_contra hcon
    rw [not_le] at hcon
    have hs_pos : 0 < s := lt_of_le_of_lt (mul_nonneg hδ ht0) hcon
    have h5 : δ * t * s < s * s := mul_lt_mul_of_pos_right hcon hs_pos
    have h6 : t * (δ * s) = δ * t * s := by ring
    have h7 : s ^ 2 = s * s := by ring
    linarith
  nlinarith

end More

section Emb

variable {n N : ℕ}

def embB (h : n ≤ N) (r : Bits n) : Bits N := fun q => if hq : q.val < n then r ⟨q.val, hq⟩ else false

lemma embB_inj (h : n ≤ N) : Function.Injective (embB h) := by
  intro r r' hr
  funext i
  have := congrFun hr (Fin.castLE h i)
  simpa [embB, Fin.castLE, i.isLt] using this

noncomputable def Pm (h : n ≤ N) : Matrix (Bits N) (Bits n) ℂ :=
  Matrix.of fun z r => if z = embB h r then 1 else 0

lemma pm_mulVec (h : n ≤ N) (ψ : Bits n → ℂ) : Pm h *ᵥ ψ = ancPad h ψ := by
  funext z
  simp only [Pm, Matrix.mulVec, dotProduct, Matrix.of_apply, ancPad, ite_mul, one_mul, zero_mul]
  by_cases hz : ∀ q : Fin N, n ≤ q.val → z q = false
  · rw [if_pos hz]
    have hze : z = embB h (fun r => z (Fin.castLE h r)) := by
      funext q
      by_cases hq : q.val < n
      · simp only [embB, hq, dif_pos]
        congr 1
      · simp only [embB, hq, dif_neg, not_false_eq_true]
        exact hz q (by omega)
    rw [Finset.sum_eq_single (fun r => z (Fin.castLE h r))]
    · rw [if_pos hze]
    · intro r _ hr
      rw [if_neg]
      intro hzr
      apply hr
      apply embB_inj h
      rw [← hzr, ← hze]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg]
    intro hzr
    apply hz
    intro q hq
    rw [hzr]
    simp [embB]
    omega

lemma pm_iso (h : n ≤ N) : (Pm h)ᴴ * Pm h = 1 := by
  ext r r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pm, Matrix.of_apply, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases hrr : r = r'
  · subst hrr; simp
  · rw [if_neg (fun h' => hrr (embB_inj h h')), if_neg hrr]

end Emb

section Main

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma triv_ext (P : Matrix ι κ ℂ) (hP : Pᴴ * P = 1) (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1) :
    (P * U * Pᴴ + (1 - P * Pᴴ))ᴴ * (P * U * Pᴴ + (1 - P * Pᴴ)) = 1 ∧
      (P * U * Pᴴ + (1 - P * Pᴴ)) * P = P * U := by
  have k1 : ∀ X : Matrix κ ι ℂ, Pᴴ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have k1' : ∀ X : Matrix κ κ ℂ, Pᴴ * (P * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have k2 : ∀ X : Matrix κ ι ℂ, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  constructor
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, k1, k1', k2]
    abel
  · simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, hP, Matrix.mul_one]
    abel

lemma main_ext (P : Matrix ι κ ℂ) (hP : Pᴴ * P = 1) (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (C : Matrix ι ι ℂ) (hC : Cᴴ * C = 1) (hC' : C * Cᴴ = 1) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hA : ∀ v, nsq ((C * P - P * U) *ᵥ v) ≤ δ ^ 2 * nsq v) :
    ∃ Ub : Matrix ι ι ℂ, Ubᴴ * Ub = 1 ∧ Ub * P = P * U ∧
      ∀ w, nsq ((C - Ub) *ᵥ w) ≤ 3 * δ ^ 2 * nsq w := by
  obtain ⟨Pr, hPr⟩ : ∃ X : Matrix ι ι ℂ, X = P * Pᴴ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ X : Matrix ι κ ℂ, X = P * U := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ X : Matrix ι κ ℂ, X = C * P - P * U := ⟨_, rfl⟩
  rw [← hAd] at hA
  have hAadj := adj_bound A δ hδ0 hA
  -- projector facts
  have hPrH : Prᴴ = Pr := by
    rw [hPr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPrPr : Pr * Pr = Pr := by
    rw [hPr, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul]
  have hPrP : Pr * P = P := by rw [hPr, Matrix.mul_assoc, hP, Matrix.mul_one]
  have hQP : (1 - Pr) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPrP, sub_self]
  have hPQ : Pᴴ * (1 - Pr) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hPr, ← Matrix.mul_assoc, hP, Matrix.one_mul, sub_self]
  have hVV : Vᴴ * V = 1 := by
    rw [hV, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hU]
  have hPrV : Pr * V = V := by rw [hV, ← Matrix.mul_assoc, hPrP]
  have hQV : (1 - Pr) * V = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPrV, sub_self]
  have hQQ : (1 - Pr) * (1 - Pr) = 1 - Pr := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hPrPr]; abel
  have hPrQ : Pr * (1 - Pr) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPrPr, sub_self]
  -- key identity `Pᴴ C = U (Pᴴ − Aᴴ C)`
  have hkey : Pᴴ * C = U * (Pᴴ - Aᴴ * C) := by
    have h1 : Cᴴ * P * U = P - Cᴴ * A := by
      rw [hAd, Matrix.mul_sub, ← Matrix.mul_assoc, hC, Matrix.one_mul, Matrix.mul_assoc]; abel
    have h2 : Cᴴ * P = (P - Cᴴ * A) * Uᴴ := by
      rw [← h1, Matrix.mul_assoc, hU', Matrix.mul_one]
    have := congrArg Matrix.conjTranspose h2
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.mul_sub] using this
  -- `T` and `G`
  obtain ⟨T, hT⟩ : ∃ X : Matrix ι ι ℂ, X = V * Pᴴ + (1 - Pr) * C * (1 - Pr) := ⟨_, rfl⟩
  have hTP : T * P = V := by
    rw [hT, Matrix.add_mul, Matrix.mul_assoc V, hP, Matrix.mul_one, Matrix.mul_assoc, hQP,
      Matrix.mul_zero, add_zero]
  have hPrT : Pr * T = V * Pᴴ := by
    rw [hT, Matrix.mul_add, ← Matrix.mul_assoc, hPrV, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hPrQ, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hQT : (1 - Pr) * T = (1 - Pr) * C * (1 - Pr) := by
    rw [hT, Matrix.mul_add, ← Matrix.mul_assoc, hQV, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
  -- vector facts
  have hnsqPr : ∀ v : ι → ℂ, nsq (Pr *ᵥ v) = nsq (Pᴴ *ᵥ v) := by
    intro v; rw [hPr, ← Matrix.mulVec_mulVec, nsq_iso P hP]
  have hQv : ∀ v : ι → ℂ, v - Pr *ᵥ v = (1 - Pr) *ᵥ v := by
    intro v; rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hpyth : ∀ v : ι → ℂ, nsq v = nsq (Pᴴ *ᵥ v) + nsq ((1 - Pr) *ᵥ v) := by
    intro v; rw [← hnsqPr, ← hQv]; exact nsq_proj Pr hPrH hPrPr v
  have hPQv : ∀ v : ι → ℂ, Pᴴ *ᵥ ((1 - Pr) *ᵥ v) = 0 := by
    intro v; rw [Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
  -- `‖Pᴴ C b‖ ≤ δ ‖b‖` for `b ⊥ S`
  have hPCb : ∀ b : ι → ℂ, Pᴴ *ᵥ b = 0 → nsq (Pᴴ *ᵥ (C *ᵥ b)) ≤ δ ^ 2 * nsq b := by
    intro b hb
    have e : Pᴴ *ᵥ (C *ᵥ b) = U *ᵥ (-(Aᴴ *ᵥ (C *ᵥ b))) := by
      rw [Matrix.mulVec_mulVec, hkey, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hb, zero_sub,
        ← Matrix.mulVec_mulVec]
    rw [e, nsq_iso U hU, nsq_neg]
    calc nsq (Aᴴ *ᵥ (C *ᵥ b)) ≤ δ ^ 2 * nsq (C *ᵥ b) := hAadj _
      _ = δ ^ 2 * nsq b := by rw [nsq_iso C hC]
  have hPT : Pᴴ * T = U * Pᴴ := by
    rw [hT, Matrix.mul_add, hV]
    rw [show Pᴴ * ((1 - Pr) * C * (1 - Pr)) = (Pᴴ * (1 - Pr)) * C * (1 - Pr) by
      simp only [Matrix.mul_assoc]]
    rw [hPQ, Matrix.zero_mul, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hP, Matrix.one_mul]
  have hTx : ∀ x : ι → ℂ, nsq (T *ᵥ x) =
      nsq (Pᴴ *ᵥ x) + nsq ((1 - Pr) *ᵥ x) - nsq (Pᴴ *ᵥ (C *ᵥ ((1 - Pr) *ᵥ x))) := by
    intro x
    have h1 := hpyth (T *ᵥ x)
    have h2 : nsq (Pᴴ *ᵥ (T *ᵥ x)) = nsq (Pᴴ *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hPT, ← Matrix.mulVec_mulVec, nsq_iso U hU]
    have h3 : (1 - Pr) *ᵥ (T *ᵥ x) = (1 - Pr) *ᵥ (C *ᵥ ((1 - Pr) *ᵥ x)) := by
      rw [Matrix.mulVec_mulVec, hQT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h4 := hpyth (C *ᵥ ((1 - Pr) *ᵥ x))
    rw [nsq_iso C hC] at h4
    rw [h1, h2, h3]
    linarith
  have hTlo : ∀ x : ι → ℂ, (1 - δ ^ 2) * nsq x ≤ nsq (T *ᵥ x) := by
    intro x
    rw [hTx, hpyth x]
    have := hPCb ((1 - Pr) *ᵥ x) (hPQv x)
    have h0 := nsq_nonneg (Pᴴ *ᵥ x)
    nlinarith
  have hThi : ∀ x : ι → ℂ, nsq (T *ᵥ x) ≤ nsq x := by
    intro x
    rw [hTx, hpyth x]
    have := nsq_nonneg (Pᴴ *ᵥ (C *ᵥ ((1 - Pr) *ᵥ x)))
    linarith
  -- the Gram matrix `G = Tᴴ T`
  have hQH : (1 - Pr)ᴴ = 1 - Pr := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPrH]
  obtain ⟨G, hG⟩ : ∃ X : Matrix ι ι ℂ, X = Tᴴ * T := ⟨_, rfl⟩
  have hGH : G.IsHermitian := by rw [hG]; exact Matrix.isHermitian_conjTranspose_mul_self T
  have hGP : G * P = P := by
    rw [hG, Matrix.mul_assoc, hTP, hT]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hQH, Matrix.add_mul, Matrix.mul_assoc, hVV, hQV, Matrix.mul_zero, Matrix.mul_one, add_zero]
  -- spectral decomposition
  have hU0 : star (hGH.eigenvectorUnitary : Matrix ι ι ℂ) * (hGH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hGH.eigenvectorUnitary.2
  have hU0' : (hGH.eigenvectorUnitary : Matrix ι ι ℂ) * star (hGH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.mul_star_self_of_mem hGH.eigenvectorUnitary.2
  obtain ⟨U0, hU0d⟩ : ∃ X : Matrix ι ι ℂ, X = (hGH.eigenvectorUnitary : Matrix ι ι ℂ) := ⟨_, rfl⟩
  rw [← hU0d] at hU0 hU0'
  obtain ⟨lam, hlamd⟩ : ∃ l : ι → ℝ, l = hGH.eigenvalues := ⟨_, rfl⟩
  have hspec : G = U0 * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U0 := by
    have := hGH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [hU0d, hlamd]
    exact this
  -- eigenvalue bounds
  have hlam_b : ∀ i, 1 - δ ^ 2 ≤ lam i ∧ lam i ≤ 1 := by
    intro i
    have he := hGH.eigenvalues_eq i
    have hu : nsq (⇑(hGH.eigenvectorBasis i) : ι → ℂ) = 1 := by
      unfold nsq
      have h := hGH.eigenvectorBasis.orthonormal.1 i
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h]
      simp
    generalize (⇑(hGH.eigenvectorBasis i) : ι → ℂ) = u at he hu
    rw [← hlamd] at he
    have hGu : G *ᵥ u = (Tᴴ * T) *ᵥ u := by rw [hG]
    have hl : lam i = nsq (T *ᵥ u) := by
      rw [he, hGu]
      unfold nsq
      rw [dot_gram]
      rfl
    rw [hl]
    constructor
    · have := hTlo u
      rw [hu] at this; linarith
    · have := hThi u
      rw [hu] at this; exact this
  have hlam_pos : ∀ i, 0 < lam i := by
    intro i
    have := (hlam_b i).1
    have : δ ^ 2 < 1 := by nlinarith
    linarith
  -- `E = G^{-1/2}`
  have hk0 : ∀ X : Matrix ι ι ℂ, star U0 * (U0 * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU0, Matrix.one_mul]
  have hk0P : ∀ X : Matrix ι κ ℂ, star U0 * (U0 * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU0, Matrix.one_mul]
  obtain ⟨dd, hdd⟩ : ∃ d : ι → ℝ, d = fun i => (Real.sqrt (lam i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ X : Matrix ι ι ℂ,
      X = U0 * Matrix.diagonal (fun i => ((dd i : ℝ) : ℂ)) * star U0 := ⟨_, rfl⟩
  have hDH : (Matrix.diagonal (fun i => ((dd i : ℝ) : ℂ)))ᴴ = Matrix.diagonal (fun i => ((dd i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hEH : Eᴴ = E := by
    rw [hE]
    simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hDH, Matrix.mul_assoc]
  have hEGE : E * G * E = 1 := by
    rw [hE, hspec]
    simp only [Matrix.mul_assoc, hk0]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    have : (fun i => ((dd i : ℝ) : ℂ) * ((lam i : ℝ) : ℂ) * ((dd i : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
      funext i
      rw [hdd]
      have hl := hlam_pos i
      have hs := Real.sqrt_pos.mpr hl
      have : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
        have h2 : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt hl.le
        calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
            = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
                (Real.sqrt (lam i))⁻¹ := by rw [h2]
          _ = 1 := by field_simp
      exact_mod_cast this
    rw [this, Matrix.diagonal_one, Matrix.one_mul, hU0']
  have hEP : E * P = P := by
    have h1 : Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * (star U0 * P) = star U0 * P := by
      have := congrArg (HMul.hMul (star U0)) hGP
      rw [hspec] at this
      simp only [Matrix.mul_assoc, hk0P] at this
      exact this
    have h2 : Matrix.diagonal (fun i => ((dd i : ℝ) : ℂ)) * (star U0 * P) = star U0 * P := by
      ext i j
      have := congrFun (congrFun h1 i) j
      rw [Matrix.diagonal_mul] at this ⊢
      by_cases hY : (star U0 * P) i j = 0
      · rw [hY, mul_zero]
      · have hl1 : ((lam i : ℝ) : ℂ) = 1 := by
          have := mul_right_cancel₀ hY (this.trans (one_mul _).symm)
          exact this
        have hl1' : lam i = 1 := by exact_mod_cast hl1
        rw [hdd]
        simp [hl1']
    rw [hE, Matrix.mul_assoc, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hU0', Matrix.one_mul]
  have hPE : Pᴴ * E = Pᴴ := by
    have := congrArg Matrix.conjTranspose hEP
    rw [Matrix.conjTranspose_mul, hEH] at this
    exact this
  -- the quadratic bound `⟨b, (1−E) G (1−E) b⟩ ≤ δ⁴ ‖b‖²`
  have hquad : ∀ b : ι → ℂ, (star b ⬝ᵥ (((1 - E) * G * (1 - E)) *ᵥ b)).re ≤ δ ^ 4 * nsq b := by
    intro b
    obtain ⟨q, hq⟩ : ∃ q : ι → ℝ, q = fun i => (1 - dd i) ^ 2 * lam i := ⟨_, rfl⟩
    have hM : (1 - E) * G * (1 - E) = U0 * Matrix.diagonal (fun i => ((q i : ℝ) : ℂ)) * star U0 := by
      have h1E : 1 - E = U0 * Matrix.diagonal (fun i => (((1 - dd i) : ℝ) : ℂ)) * star U0 := by
        rw [hE]
        have : (1 : Matrix ι ι ℂ) = U0 * Matrix.diagonal (fun _ => (1 : ℂ)) * star U0 := by
          rw [Matrix.diagonal_one, Matrix.mul_one, hU0']
        conv_lhs => rw [this]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
        congr 2
        funext i
        push_cast; ring
      rw [h1E, hspec]
      simp only [Matrix.mul_assoc, hk0]
      rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      congr 2
      funext i
      rw [hq]
      push_cast; ring
    have hqb : ∀ i, q i ≤ δ ^ 4 := by
      intro i
      rw [hq, hdd]
      show (1 - (Real.sqrt (lam i))⁻¹) ^ 2 * lam i ≤ δ ^ 4
      have hl := hlam_pos i
      obtain ⟨hlo, hhi⟩ := hlam_b i
      set t := Real.sqrt (lam i) with ht
      have htpos : 0 < t := Real.sqrt_pos.mpr hl
      have hlt : lam i = t * t := (Real.mul_self_sqrt hl.le).symm
      have ht1 : t ≤ 1 := by
        rw [ht]; calc Real.sqrt (lam i) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hhi
          _ = 1 := Real.sqrt_one
      have hδ2 : δ ^ 2 < 1 := by nlinarith
      have ht2 : 1 - δ ^ 2 ≤ t := by
        have h0 : 0 ≤ 1 - δ ^ 2 := by linarith
        have : 1 - δ ^ 2 ≤ Real.sqrt (1 - δ ^ 2) := by
          have h1 : (1 - δ ^ 2) * (1 - δ ^ 2) ≤ 1 - δ ^ 2 := by nlinarith
          calc 1 - δ ^ 2 = Real.sqrt ((1 - δ ^ 2) * (1 - δ ^ 2)) := (Real.sqrt_mul_self h0).symm
            _ ≤ Real.sqrt (1 - δ ^ 2) := Real.sqrt_le_sqrt h1
        exact this.trans (Real.sqrt_le_sqrt hlo)
      have e : (1 - t⁻¹) ^ 2 * lam i = (1 - t) ^ 2 := by
        rw [hlt]; field_simp; ring
      rw [e]
      have h3 : 0 ≤ 1 - t := by linarith
      have h4 : 1 - t ≤ δ ^ 2 := by linarith
      nlinarith
    rw [hM]
    have e1 : star b ⬝ᵥ ((U0 * Matrix.diagonal (fun i => ((q i : ℝ) : ℂ)) * star U0) *ᵥ b) =
        star (star U0 *ᵥ b) ⬝ᵥ (Matrix.diagonal (fun i => ((q i : ℝ) : ℂ)) *ᵥ (star U0 *ᵥ b)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [e1]
    set c := star U0 *ᵥ b with hc
    have hnc : nsq c = nsq b := by
      rw [hc]
      apply nsq_iso
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
      exact hU0'
    rw [← hnc, nsq_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have : (star (c i) * (((q i : ℝ) : ℂ) * c i)).re = q i * ‖c i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hqb i) (by positivity)
  -- the extension `Ub = T E`
  refine ⟨T * E, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hEH, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, ← hG,
      ← Matrix.mul_assoc]
    exact hEGE
  · rw [Matrix.mul_assoc, hEP, hTP, hV]
  · intro w
    -- first component
    have hc1 : Pᴴ * (C - T * E) = -(U * (Aᴴ * C)) := by
      rw [Matrix.mul_sub, hkey, ← Matrix.mul_assoc, hPT, Matrix.mul_assoc, hPE, Matrix.mul_sub]
      abel
    have hy1 : nsq (Pᴴ *ᵥ ((C - T * E) *ᵥ w)) ≤ δ ^ 2 * nsq w := by
      rw [Matrix.mulVec_mulVec, hc1, Matrix.neg_mulVec, nsq_neg, ← Matrix.mulVec_mulVec,
        nsq_iso U hU, ← Matrix.mulVec_mulVec]
      calc nsq (Aᴴ *ᵥ (C *ᵥ w)) ≤ δ ^ 2 * nsq (C *ᵥ w) := hAadj _
        _ = δ ^ 2 * nsq w := by rw [nsq_iso C hC]
    -- second component
    have hEPr : E * Pr = Pr := by rw [hPr, ← Matrix.mul_assoc, hEP]
    have hPrE : Pr * E = Pr := by rw [hPr, Matrix.mul_assoc, hPE]
    have hc2 : (1 - Pr) * (C - T * E) = (1 - Pr) * A * Pᴴ + (1 - Pr) * C * (1 - E) := by
      have hQE : (1 - Pr) * E = E - Pr := by rw [Matrix.sub_mul, Matrix.one_mul, hPrE]
      have h1 : (1 - Pr) * (T * E) = (1 - Pr) * C * (E - Pr) := by
        rw [← Matrix.mul_assoc, hQT, Matrix.mul_assoc ((1 - Pr) * C), hQE]
      have h2 : (1 - Pr) * C * Pr = (1 - Pr) * A * Pᴴ := by
        have e1 : (1 - Pr) * A = (1 - Pr) * C * P := by
          rw [hAd, Matrix.mul_sub (1 - Pr) (C * P) (P * U), ← Matrix.mul_assoc (1 - Pr) P U, hQP,
            Matrix.zero_mul, sub_zero, Matrix.mul_assoc]
        rw [e1, hPr, Matrix.mul_assoc ((1 - P * Pᴴ) * C) P Pᴴ]
      rw [Matrix.mul_sub, h1, ← h2]
      simp only [Matrix.mul_sub, Matrix.mul_one]
      abel
    -- the two pieces
    set b := (1 - Pr) *ᵥ w with hb
    have hPb : Pᴴ *ᵥ b = 0 := hPQv w
    have h1Eb : (1 - E) *ᵥ w = (1 - E) *ᵥ b := by
      have : (1 - E) * Pr = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hEPr, sub_self]
      rw [hb, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, this, sub_zero]
    set z := (1 - E) *ᵥ b with hz
    have hPz : Pᴴ *ᵥ z = 0 := by
      rw [hz, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPE, sub_self,
        Matrix.zero_mulVec]
    have hQz : (1 - Pr) *ᵥ z = z := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPr, ← Matrix.mulVec_mulVec, hPz,
        Matrix.mulVec_zero, sub_zero]
    have hTz : T *ᵥ z = (1 - Pr) *ᵥ (C *ᵥ z) := by
      have e1 : (V * Pᴴ) *ᵥ z = 0 := by rw [← Matrix.mulVec_mulVec, hPz, Matrix.mulVec_zero]
      have e2 : ((1 - Pr) * C * (1 - Pr)) *ᵥ z = (1 - Pr) *ᵥ (C *ᵥ z) := by
        rw [← Matrix.mulVec_mulVec, hQz, ← Matrix.mulVec_mulVec]
      rw [hT, Matrix.add_mulVec, e1, e2, zero_add]
    have hpiece2 : nsq ((1 - Pr) *ᵥ (C *ᵥ z)) ≤ δ ^ 4 * nsq b := by
      rw [← hTz]
      have e : nsq (T *ᵥ z) = (star b ⬝ᵥ (((1 - E) * G * (1 - E)) *ᵥ b)).re := by
        unfold nsq
        rw [← dot_gram, ← hG, hz, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEH, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
      rw [e]
      exact hquad b
    have hpiece1 : nsq ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w))) ≤ δ ^ 2 * nsq (Pᴴ *ᵥ w) := by
      have := hpyth (A *ᵥ (Pᴴ *ᵥ w))
      have h0 := nsq_nonneg (Pᴴ *ᵥ (A *ᵥ (Pᴴ *ᵥ w)))
      have := hA (Pᴴ *ᵥ w)
      linarith
    have hy2 : nsq ((1 - Pr) *ᵥ ((C - T * E) *ᵥ w)) ≤
        (δ * Real.sqrt (nsq (Pᴴ *ᵥ w)) + δ ^ 2 * Real.sqrt (nsq b)) ^ 2 := by
      have hsplit : (1 - Pr) *ᵥ ((C - T * E) *ᵥ w) =
          (1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w)) + (1 - Pr) *ᵥ (C *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, hc2, Matrix.add_mulVec, ← h1Eb]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hsplit]
      have hs := sqrt_nsq_add ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w))) ((1 - Pr) *ᵥ (C *ᵥ z))
      have h1 : Real.sqrt (nsq ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w)))) ≤ δ * Real.sqrt (nsq (Pᴴ *ᵥ w)) := by
        calc Real.sqrt (nsq ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w))))
            ≤ Real.sqrt (δ ^ 2 * nsq (Pᴴ *ᵥ w)) := Real.sqrt_le_sqrt hpiece1
          _ = δ * Real.sqrt (nsq (Pᴴ *ᵥ w)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0]
      have h2 : Real.sqrt (nsq ((1 - Pr) *ᵥ (C *ᵥ z))) ≤ δ ^ 2 * Real.sqrt (nsq b) := by
        calc Real.sqrt (nsq ((1 - Pr) *ᵥ (C *ᵥ z)))
            ≤ Real.sqrt (δ ^ 4 * nsq b) := Real.sqrt_le_sqrt hpiece2
          _ = δ ^ 2 * Real.sqrt (nsq b) := by
            rw [Real.sqrt_mul (by positivity), show δ ^ 4 = (δ ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
      have hsum : Real.sqrt (nsq ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w)) + (1 - Pr) *ᵥ (C *ᵥ z))) ≤
          δ * Real.sqrt (nsq (Pᴴ *ᵥ w)) + δ ^ 2 * Real.sqrt (nsq b) := hs.trans (add_le_add h1 h2)
      have hnn := nsq_nonneg ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w)) + (1 - Pr) *ᵥ (C *ᵥ z))
      calc nsq ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w)) + (1 - Pr) *ᵥ (C *ᵥ z))
          = Real.sqrt (nsq ((1 - Pr) *ᵥ (A *ᵥ (Pᴴ *ᵥ w)) + (1 - Pr) *ᵥ (C *ᵥ z))) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ ≤ (δ * Real.sqrt (nsq (Pᴴ *ᵥ w)) + δ ^ 2 * Real.sqrt (nsq b)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
    -- combine
    have hw := hpyth w
    have hy := hpyth ((C - T * E) *ᵥ w)
    rw [hy]
    set x1 := Real.sqrt (nsq (Pᴴ *ᵥ w))
    set x2 := Real.sqrt (nsq b)
    have hx1 : nsq (Pᴴ *ᵥ w) = x1 ^ 2 := (Real.sq_sqrt (nsq_nonneg _)).symm
    have hx2 : nsq b = x2 ^ 2 := (Real.sq_sqrt (nsq_nonneg _)).symm
    have hx1n : 0 ≤ x1 := Real.sqrt_nonneg _
    have hx2n : 0 ≤ x2 := Real.sqrt_nonneg _
    have hδδ : δ ^ 2 ≤ δ := by nlinarith
    have key : (δ * x1 + δ ^ 2 * x2) ^ 2 ≤ 2 * δ ^ 2 * (x1 ^ 2 + x2 ^ 2) := by
      have h1 : δ * x1 + δ ^ 2 * x2 ≤ δ * (x1 + x2) := by nlinarith
      have h2 : 0 ≤ δ * x1 + δ ^ 2 * x2 := by positivity
      have h3 : (δ * x1 + δ ^ 2 * x2) ^ 2 ≤ (δ * (x1 + x2)) ^ 2 := pow_le_pow_left₀ h2 h1 2
      nlinarith [sq_nonneg (x1 - x2)]
    have hw' : nsq w = x1 ^ 2 + x2 ^ 2 := by rw [hw, hx1, ← hx2]
    calc nsq (Pᴴ *ᵥ ((C - T * E) *ᵥ w)) + nsq ((1 - Pr) *ᵥ ((C - T * E) *ᵥ w))
        ≤ δ ^ 2 * nsq w + 2 * δ ^ 2 * (x1 ^ 2 + x2 ^ 2) := add_le_add hy1 (hy2.trans key)
      _ = 3 * δ ^ 2 * nsq w := by rw [hw']; ring

end Main

lemma opNorm_le_of {N : ℕ} (M : Matrix (Bits N) (Bits N) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hM : ∀ v, Real.sqrt (nsq (M *ᵥ v)) ≤ c * Real.sqrt (nsq v)) : opNorm M ≤ c := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  obtain ⟨v, rfl⟩ : ∃ v, x = WithLp.toLp 2 v := ⟨WithLp.ofLp x, rfl⟩
  rw [Matrix.toEuclideanCLM_toLp, norm_toLp, norm_toLp]
  exact hM v

lemma vecNorm_eq {N : ℕ} (v : Bits N → ℂ) : vecNorm v = Real.sqrt (nsq v) := by
  rw [vecNorm, nsq_eq]

end L53

open scoped Matrix

theorem solution {n N : ℕ} (h : n ≤ N) (U : Matrix (Bits n) (Bits n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (C : Matrix (Bits N) (Bits N) ℂ)
    (hC : C ∈ Matrix.unitaryGroup (Bits N) ℂ) (ε : ℝ)
    (hε : ∀ ψ : Bits n → ℂ, vecNorm ψ = 1 →
      vecNorm (C.mulVec (ancPad h ψ) - ancPad h (U.mulVec ψ)) ≤ ε / 2) :
    ∃ Ub : Matrix (Bits N) (Bits N) ℂ, IsExtension h U Ub ∧ opNorm (C - Ub) ≤ ε := by
  have hU1 : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hU; rwa [Matrix.star_eq_conjTranspose] at this
  have hU2 : U * Uᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hU; rwa [Matrix.star_eq_conjTranspose] at this
  have hC1 : Cᴴ * C = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hC; rwa [Matrix.star_eq_conjTranspose] at this
  have hC2 : C * Cᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hC; rwa [Matrix.star_eq_conjTranspose] at this
  have hP := L53.pm_iso h
  -- `ε ≥ 0`
  have hε0 : 0 ≤ ε := by
    let ψ0 : Bits n → ℂ := fun r => if r = (fun _ => false) then 1 else 0
    have h1 : vecNorm ψ0 = 1 := by
      rw [vecNorm]
      have : ∑ z, ‖ψ0 z‖ ^ 2 = 1 := by
        simp only [ψ0]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp
        · intro b _ hb; simp [hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [this, Real.sqrt_one]
    have := hε ψ0 h1
    have h2 : 0 ≤ vecNorm (C.mulVec (ancPad h ψ0) - ancPad h (U.mulVec ψ0)) := Real.sqrt_nonneg _
    linarith
  set δ := ε / 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- the hypothesis as a bound on `C P − P U`
  have hA : ∀ v, L53.nsq ((C * L53.Pm h - L53.Pm h * U) *ᵥ v) ≤ δ ^ 2 * L53.nsq v := by
    apply L53.bound_all
    intro ψ hψ
    have hv : vecNorm ψ = 1 := by rw [L53.vecNorm_eq, hψ, Real.sqrt_one]
    have := hε ψ hv
    have e : C.mulVec (ancPad h ψ) - ancPad h (U.mulVec ψ) = (C * L53.Pm h - L53.Pm h * U) *ᵥ ψ := by
      rw [← L53.pm_mulVec, ← L53.pm_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [e, L53.vecNorm_eq] at this
    have h0 := L53.nsq_nonneg ((C * L53.Pm h - L53.Pm h * U) *ᵥ ψ)
    calc L53.nsq ((C * L53.Pm h - L53.Pm h * U) *ᵥ ψ)
        = Real.sqrt (L53.nsq ((C * L53.Pm h - L53.Pm h * U) *ᵥ ψ)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ δ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  have hext : ∀ Ub : Matrix (Bits N) (Bits N) ℂ, Ubᴴ * Ub = 1 → Ub * L53.Pm h = L53.Pm h * U →
      IsExtension h U Ub := by
    intro Ub h1 h2
    refine ⟨?_, fun ψ => ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; exact h1
    · rw [← L53.pm_mulVec, ← L53.pm_mulVec, Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec]
  by_cases hδ1 : δ < 1
  · obtain ⟨Ub, hUb1, hUbP, hUbB⟩ := L53.main_ext (L53.Pm h) hP U hU1 hU2 C hC1 hC2 δ hδ0 hδ1 hA
    refine ⟨Ub, hext Ub hUb1 hUbP, ?_⟩
    apply L53.opNorm_le_of _ ε hε0
    intro v
    have hb := hUbB v
    have h3 : 3 * δ ^ 2 * L53.nsq v ≤ ε ^ 2 * L53.nsq v := by
      have := L53.nsq_nonneg v
      have : 3 * δ ^ 2 ≤ ε ^ 2 := by rw [hδ]; nlinarith
      nlinarith
    calc Real.sqrt (L53.nsq ((C - Ub) *ᵥ v)) ≤ Real.sqrt (ε ^ 2 * L53.nsq v) :=
          Real.sqrt_le_sqrt (hb.trans h3)
      _ = ε * Real.sqrt (L53.nsq v) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε0]
  · obtain ⟨h1, h2⟩ := L53.triv_ext (L53.Pm h) hP U hU1
    refine ⟨_, hext _ h1 h2, ?_⟩
    apply L53.opNorm_le_of _ ε hε0
    intro v
    have hε2 : 2 ≤ ε := by rw [hδ, not_lt] at hδ1; linarith
    rw [Matrix.sub_mulVec]
    have hs := L53.sqrt_nsq_add (C *ᵥ v) (-((L53.Pm h * U * (L53.Pm h)ᴴ + (1 - L53.Pm h * (L53.Pm h)ᴴ)) *ᵥ v))
    rw [← sub_eq_add_neg, L53.nsq_neg, L53.nsq_iso C hC1, L53.nsq_iso _ h1] at hs
    have := Real.sqrt_nonneg (L53.nsq v)
    calc Real.sqrt (L53.nsq (C *ᵥ v - (L53.Pm h * U * (L53.Pm h)ᴴ + (1 - L53.Pm h * (L53.Pm h)ᴴ)) *ᵥ v))
        ≤ Real.sqrt (L53.nsq v) + Real.sqrt (L53.nsq v) := hs
      _ ≤ ε * Real.sqrt (L53.nsq v) := by nlinarith
