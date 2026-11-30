-- Prove2me | solution 1 for LeeYangGap.SpectralGap.gibbs_two_insertion_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:17:24.803484+00:00
-- url     : https://prove2.me/submissions/017fec1b-e0f5-4d2f-b899-96ce356aebdb

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_58.hex_b7.Thm_LeeYangGap_SpectralGap_mexp_smul_hermitian
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

lemma SPEC_col_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Operator ι) (j : ι) :
    ∑ i, ‖X i j‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec X (EuclideanSpace.single j (1 : ℂ))
  have h1 : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  have h2 : ‖(EuclideanSpace.equiv ι ℂ).symm (X *ᵥ ⇑(EuclideanSpace.single j (1 : ℂ)))‖ ^ 2
      = ∑ i, ‖X i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext i
    simp
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma SPEC_row_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Operator ι) (j : ι) :
    ∑ i, ‖X j i‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  have := SPEC_col_sq_le Xᴴ j
  rw [Matrix.l2_opNorm_conjTranspose] at this
  simpa [Matrix.conjTranspose_apply, norm_star] using this

lemma SPEC_cs {ι : Type*} [Fintype ι] (f g : ι → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 ≤ a ^ 2) (hg : ∑ i, g i ^ 2 ≤ b ^ 2) :
    ∑ i, f i * g i ≤ a * b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have : (∑ i, f i * g i) ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul hf hg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))
  exact abs_le_of_sq_le_sq' this (by positivity) |>.2

lemma SPEC_unitary_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Operator ι)
    (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← Matrix.star_eq_conjTranspose, hU] at h
  have h1 : ‖(1 : Operator ι)‖ ≤ 1 := by
    by_cases hne : Nonempty ι
    · exact le_of_eq norm_one
    · have : (1 : Operator ι) = 0 := by
        ext i; exact (hne ⟨i⟩).elim
      rw [this, norm_zero]; norm_num
  nlinarith [norm_nonneg U]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι)
    (hH : H.IsHermitian) (A B : Operator ι) (s β : ℝ) (hs : 0 ≤ s) (hsβ : s ≤ β) :
    ‖Matrix.trace (A * mexp ((-s : ℂ) • H) * B * mexp ((-(β - s) : ℂ) • H))‖ ≤
      ‖A‖ * ‖B‖ * (Matrix.trace (mexp ((-β : ℂ) • H))).re := by
  set U : Operator ι := (hH.eigenvectorUnitary : Operator ι) with hUdef
  set E := hH.eigenvalues with hE
  have hUs : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hsU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUn : ‖U‖ ≤ 1 := SPEC_unitary_norm_le U hsU
  have hsUn : ‖star U‖ ≤ 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]; exact hUn
  set At := star U * A * U with hAt
  set Bt := star U * B * U with hBt
  have hAtn : ‖At‖ ≤ ‖A‖ := by
    calc ‖At‖ ≤ ‖star U‖ * ‖A‖ * ‖U‖ := by
          exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := by ring
  have hBtn : ‖Bt‖ ≤ ‖B‖ := by
    calc ‖Bt‖ ≤ ‖star U‖ * ‖B‖ * ‖U‖ := by
          exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖B‖ * 1 := by gcongr
      _ = ‖B‖ := by ring
  set x : ι → ℝ := fun l => Real.exp (-β * E l) with hx
  -- trace expansions
  have hexp : ∀ c : ℂ, mexp (c • H) = U * Matrix.diagonal (fun l => Complex.exp (c * E l)) * star U :=
    fun c => mexp_smul_hermitian H hH c
  have htr : Matrix.trace (A * mexp ((-s : ℂ) • H) * B * mexp ((-(β - s) : ℂ) • H)) =
      ∑ l, ∑ l', At l l' * Complex.exp ((-s : ℂ) * E l') * Bt l' l *
        Complex.exp ((-(β - s) : ℂ) * E l) := by
    rw [hexp, hexp]
    rw [show A * (U * Matrix.diagonal (fun l => Complex.exp ((-s : ℂ) * E l)) * star U) * B *
        (U * Matrix.diagonal (fun l => Complex.exp ((-(β - s) : ℂ) * E l)) * star U) =
        (A * (U * Matrix.diagonal (fun l => Complex.exp ((-s : ℂ) * E l)) * star U) * B *
        (U * Matrix.diagonal (fun l => Complex.exp ((-(β - s) : ℂ) * E l)))) * star U by
          simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    rw [show star U * (A * (U * Matrix.diagonal (fun l => Complex.exp ((-s : ℂ) * E l)) * star U) * B *
        (U * Matrix.diagonal (fun l => Complex.exp ((-(β - s) : ℂ) * E l)))) =
        At * Matrix.diagonal (fun l => Complex.exp ((-s : ℂ) * E l)) * Bt *
          Matrix.diagonal (fun l => Complex.exp ((-(β - s) : ℂ) * E l)) by
          simp only [hAt, hBt, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag]
    congr 1; ext i
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    congr 1; ext j
    rw [Matrix.mul_diagonal]
  have htrβ : (Matrix.trace (mexp ((-β : ℂ) • H))).re = ∑ l, x l := by
    rw [hexp, Matrix.trace_mul_cycle, hsU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    congr 1; ext l
    rw [hx]; simp only
    rw [show (-(β : ℂ)) * (E l : ℂ) = ((-β * E l : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  rw [htr, htrβ]
  -- choose t with s = t β
  obtain ⟨t, ht0, ht1, hst, hbst⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ s = t * β ∧ β - s = (1 - t) * β := by
    by_cases hβ0 : β = 0
    · have hs0 : s = 0 := le_antisymm (hβ0 ▸ hsβ) hs
      refine ⟨0, le_refl _, zero_le_one, ?_, ?_⟩
      · rw [hs0, hβ0]; ring
      · rw [hs0, hβ0]; ring
    · have hβp : 0 < β := lt_of_le_of_ne (hs.trans hsβ) (Ne.symm hβ0)
      refine ⟨s / β, div_nonneg hs hβp.le, (div_le_one hβp).2 hsβ, ?_, ?_⟩
      · field_simp
      · field_simp
  set c : ι → ι → ℝ := fun l l' => ‖At l l'‖ * ‖Bt l' l‖ with hc
  have hcpos : ∀ l l', 0 ≤ c l l' := fun l l' => by positivity
  have hcol : ∀ l', ∑ l, c l l' ≤ ‖A‖ * ‖B‖ := by
    intro l'
    calc ∑ l, c l l' ≤ ‖At‖ * ‖Bt‖ :=
          SPEC_cs (fun l => ‖At l l'‖) (fun l => ‖Bt l' l‖) _ _ (norm_nonneg _) (norm_nonneg _)
            (SPEC_col_sq_le At l') (SPEC_row_sq_le Bt l')
      _ ≤ ‖A‖ * ‖B‖ := mul_le_mul hAtn hBtn (norm_nonneg _) (norm_nonneg _)
  have hrow : ∀ l, ∑ l', c l l' ≤ ‖A‖ * ‖B‖ := by
    intro l
    calc ∑ l', c l l' ≤ ‖At‖ * ‖Bt‖ :=
          SPEC_cs (fun l' => ‖At l l'‖) (fun l' => ‖Bt l' l‖) _ _ (norm_nonneg _) (norm_nonneg _)
            (SPEC_row_sq_le At l) (SPEC_col_sq_le Bt l)
      _ ≤ ‖A‖ * ‖B‖ := mul_le_mul hAtn hBtn (norm_nonneg _) (norm_nonneg _)
  have hterm : ∀ l l', ‖At l l' * Complex.exp ((-s : ℂ) * E l') * Bt l' l *
        Complex.exp ((-(β - s) : ℂ) * E l)‖ ≤ c l l' * (t * x l' + (1 - t) * x l) := by
    intro l l'
    have e1 : ‖Complex.exp ((-s : ℂ) * E l')‖ = Real.exp (-s * E l') := by
      rw [Complex.norm_exp]; congr 1; simp
    have e2 : ‖Complex.exp ((-(β - s) : ℂ) * E l)‖ = Real.exp (-(β - s) * E l) := by
      rw [Complex.norm_exp]; congr 1; simp
    rw [norm_mul, norm_mul, norm_mul, e1, e2]
    have hconv : Real.exp (-s * E l') * Real.exp (-(β - s) * E l) ≤ t * x l' + (1 - t) * x l := by
      rw [← Real.exp_add]
      have := convexOn_exp.2 (Set.mem_univ (-β * E l')) (Set.mem_univ (-β * E l)) ht0
        (by linarith : 0 ≤ 1 - t) (by ring)
      simp only [smul_eq_mul] at this
      have key : -s * E l' + -(β - s) * E l = t * (-β * E l') + (1 - t) * (-β * E l) := by
        rw [hst]; ring
      rw [key]; exact this
    calc ‖At l l'‖ * Real.exp (-s * E l') * ‖Bt l' l‖ * Real.exp (-(β - s) * E l)
        = c l l' * (Real.exp (-s * E l') * Real.exp (-(β - s) * E l)) := by rw [hc]; ring
      _ ≤ c l l' * (t * x l' + (1 - t) * x l) := mul_le_mul_of_nonneg_left hconv (hcpos l l')
  have hxpos : ∀ l, 0 ≤ x l := fun l => (Real.exp_pos _).le
  calc ‖∑ l, ∑ l', At l l' * Complex.exp ((-s : ℂ) * E l') * Bt l' l *
        Complex.exp ((-(β - s) : ℂ) * E l)‖
      ≤ ∑ l, ∑ l', c l l' * (t * x l' + (1 - t) * x l) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l' _ => hterm l l')
    _ = t * ∑ l', x l' * ∑ l, c l l' + (1 - t) * ∑ l, x l * ∑ l', c l l' := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun l l' => c l l' * (t * x l'))]
        congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring)
    _ ≤ t * ∑ l', x l' * (‖A‖ * ‖B‖) + (1 - t) * ∑ l, x l * (‖A‖ * ‖B‖) := by
        have h1 : ∑ l', x l' * ∑ l, c l l' ≤ ∑ l', x l' * (‖A‖ * ‖B‖) :=
          Finset.sum_le_sum fun l' _ => mul_le_mul_of_nonneg_left (hcol l') (hxpos l')
        have h2 : ∑ l, x l * ∑ l', c l l' ≤ ∑ l, x l * (‖A‖ * ‖B‖) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hrow l) (hxpos l)
        have h3 : 0 ≤ 1 - t := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 ht0, mul_le_mul_of_nonneg_left h2 h3]
    _ = ‖A‖ * ‖B‖ * ∑ l, x l := by
        rw [← Finset.sum_mul]
        ring
