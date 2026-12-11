-- Prove2me | solution 1 for ProperHalfspace.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:33:14.890119+00:00
-- url     : https://prove2.me/submissions/54b8ad1d-fb29-467a-bf54-857e2e5cebe2

import Definitions.hex_27.hex_11.Def_ProperHalfspace_TopEigenspace

open ProperHalfspace
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

private theorem quadForm_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadForm M x = inner ℝ x (Matrix.toEuclideanLin M x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [quadForm, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct, Matrix.mulVec, WithLp.ofLp_toLp, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : M.PosSemidef)
    (htr : M.trace ≤ 1) (lamE : ℝ) (hlam : 0 < lamE) :
    (Module.finrank ℝ (topEigenspace M lamE) : ℝ) ≤ lamE⁻¹ ∧
    (∀ x : EuclideanSpace ℝ ι,
      inner ℝ x ((topEigenspace M lamE).starProjection x) ≤ lamE⁻¹ * quadForm M x) ∧
    (∀ v ∈ (topEigenspace M lamE)ᗮ, ‖v‖ = 1 → quadForm M v ≤ lamE) ∧
    (∀ tdiag : ℝ, (∀ i, M i i ≤ tdiag) → ∀ u ∈ topEigenspace M lamE, ‖u‖ = 1 →
      ∀ i, |u i| ≤ Real.sqrt (tdiag / lamE)) := by
  classical
  let E := topEigenspace M lamE
  let A := Matrix.toEuclideanLin M
  let b := hM.isHermitian.eigenvectorBasis
  let ev := hM.isHermitian.eigenvalues
  let c (x : EuclideanSpace ℝ ι) (i : ι) := inner ℝ (b i) x
  let High := {i : ι // lamE ≤ ev i}
  have hsym : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have heigen (i : ι) : A (b i) = ev i • b i := by
    apply WithLp.ofLp_injective
    exact hM.isHermitian.mulVec_eigenvectorBasis i
  have hcoeff (x : EuclideanSpace ℝ ι) (i : ι) : c (A x) i = ev i * c x i := by
    change inner ℝ (b i) (A x) = _
    rw [← hsym, heigen, real_inner_smul_left]
  have hbHigh (i : ι) (hi : lamE ≤ ev i) : b i ∈ E := by
    exact (le_iSup (fun μ : {μ : ℝ // lamE ≤ μ} => Module.End.eigenspace A μ)
      ⟨ev i, hi⟩) (Module.End.mem_eigenspace_iff.mpr (heigen i))
  -- The supremum of eigenspaces is spanned by the selected basis vectors.
  let S := Submodule.span ℝ (Set.range fun i : High => b i.1)
  have hspan : E = S := by
    apply le_antisymm
    · change (⨆ μ : {μ : ℝ // lamE ≤ μ}, Module.End.eigenspace A μ) ≤ S
      apply iSup_le
      intro μ x hx
      have hx' := Module.End.mem_eigenspace_iff.mp hx
      rw [← b.sum_repr' x]
      apply S.sum_mem
      intro i _
      change c x i • b i ∈ S
      by_cases hi : lamE ≤ ev i
      · exact S.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have h := hcoeff x i
        rw [hx'] at h
        change inner ℝ (b i) ((μ : ℝ) • x) = _ at h
        rw [inner_smul_right] at h
        change (μ : ℝ) * c x i = ev i * c x i at h
        have hz : c x i = 0 := by
          rcases mul_eq_zero.mp (show ((μ : ℝ) - ev i) * c x i = 0 by linarith) with he | he
          · exact False.elim (hi (by linarith [μ.property]))
          · exact he
        simp [hz]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hbHigh i i.property
  have hlow (x : EuclideanSpace ℝ ι) (hx : x ∈ E) (i : ι) (hi : ¬ lamE ≤ ev i) :
      c x i = 0 := by
    rw [hspan] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      change inner ℝ (b i) (b j) = 0
      exact b.orthonormal.inner_eq_zero (fun h => hi (h ▸ j.property))
    · simp [c]
    · intro x y _ _ hx hy
      simp only [c, inner_add_right, hx, hy, add_zero]
    · intro a x _ hx
      simp only [c, inner_smul_right, hx, mul_zero]
  have inner_sum (x y : EuclideanSpace ℝ ι) :
      inner ℝ x y = ∑ i, c x i * c y i := by
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) x]
  have hquad (x : EuclideanSpace ℝ ι) : quadForm M x = ∑ i, ev i * c x i ^ 2 := by
    rw [quadForm_eq_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change c x i * c (A x) i = _
      rw [hcoeff]
      ring
  have hnorm (x : EuclideanSpace ℝ ι) : ∑ i, c x i ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp only [pow_two]
  -- Orthogonal projection keeps exactly the selected coordinates.
  have hpcoeff (x : EuclideanSpace ℝ ι) (i : ι) :
      c (E.starProjection x) i = if lamE ≤ ev i then c x i else 0 := by
    by_cases hi : lamE ≤ ev i
    · change inner ℝ (b i) (E.starProjection x) = _
      rw [← E.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
        (hbHigh i hi), if_pos hi]
    · rw [if_neg hi]
      exact hlow _ (E.starProjection_apply_mem x) _ hi
  have hproject (x : EuclideanSpace ℝ ι) : inner ℝ x (E.starProjection x) ≤ lamE⁻¹ * quadForm M x := by
    rw [inner_sum, hquad, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hpcoeff]
    split_ifs with hi
    · have h : 1 ≤ lamE⁻¹ * ev i := by
        rw [← div_eq_inv_mul, le_div_iff₀ hlam, one_mul]
        exact hi
      rw [← mul_assoc, ← pow_two]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg (c x i))
    · rw [mul_zero]
      exact mul_nonneg (inv_nonneg.mpr hlam.le) (mul_nonneg (hM.eigenvalues_nonneg i) (sq_nonneg _))
  refine ⟨?_, hproject, ?_, ?_⟩
  · change (Module.finrank ℝ E : ℝ) ≤ lamE⁻¹
    have hdim : Module.finrank ℝ E = Fintype.card High := by
      rw [hspan]
      exact finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
    rw [hdim, ← one_div, le_div_iff₀ hlam, mul_comm]
    let s : Finset ι := Finset.univ.filter (fun i => lamE ≤ ev i)
    have hcard : Fintype.card High = s.card := Fintype.card_subtype _
    rw [hcard]
    calc
      lamE * (s.card : ℝ) = ∑ _i ∈ s, lamE := by simp [mul_comm]
      _ ≤ ∑ i ∈ s, ev i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, ev i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        hM.eigenvalues_nonneg i
      _ = M.trace := hM.isHermitian.trace_eq_sum_eigenvalues.symm
      _ ≤ 1 := htr
  · intro v hv hvunit
    rw [hquad]
    calc
      ∑ i, ev i * c v i ^ 2 ≤ ∑ i, lamE * c v i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : lamE ≤ ev i
        · have hz : c v i = 0 := (E.mem_orthogonal v).mp hv _ (hbHigh i hi)
          simp [hz]
        · exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
      _ = lamE := by rw [← Finset.mul_sum, hnorm, hvunit, one_pow, mul_one]
  · intro tdiag hdiag u hu hunit i
    -- Test the projection inequality on the ambient coordinate vector.
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
    have hentry : inner ℝ e u = u i := by simp [e, EuclideanSpace.inner_single_left]
    have hdiagForm : quadForm M e = M i i := by
      classical
      simp [quadForm, e, PiLp.single_apply, ite_mul, mul_ite]
    have hprojNorm : inner ℝ e (E.starProjection e) = ‖E.starProjection e‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hfix := Submodule.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem e)
      simpa only [hfix] using (E.inner_starProjection_left_eq_right e (E.starProjection e)).symm
    have hbound : ‖E.starProjection e‖ ^ 2 ≤ tdiag / lamE := by
      rw [← hprojNorm, div_eq_inv_mul]
      exact (hproject e).trans (by rw [hdiagForm]; gcongr; exact hdiag i)
    have hcoord : |u i| ≤ ‖E.starProjection e‖ := by
      have hfix : E.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
      have heq : inner ℝ (E.starProjection e) u = u i := by
        rw [E.inner_starProjection_left_eq_right, hfix, hentry]
      rw [← heq]
      simpa only [hunit, mul_one] using abs_real_inner_le_norm (E.starProjection e) u
    exact hcoord.trans (Real.le_sqrt_of_sq_le hbound)
