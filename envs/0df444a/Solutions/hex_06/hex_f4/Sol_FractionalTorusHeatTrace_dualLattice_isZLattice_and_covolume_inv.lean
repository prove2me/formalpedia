-- Prove2me | solution 1 for FractionalTorusHeatTrace.dualLattice_isZLattice_and_covolume_inv
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-01T09:33:18.191144+00:00
-- url     : https://prove2.me/submissions/d0f97da3-652a-40e8-be3d-4cb457be842d

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

open FractionalTorusHeatTrace MeasureTheory Module

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology (dualLattice Λ) ∧
    (∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ)) ∧
    torusCovolume (dualLattice Λ) = (torusCovolume Λ)⁻¹ := by
  classical
  let _ := hd
  let E := EuclideanSpace ℝ (Fin d)
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let B₀ : Basis (Module.Free.ChooseBasisIndex ℤ Λ) ℝ E := b₀.ofZLatticeBasis ℝ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = d := by
    rw [← finrank_eq_card_basis B₀, finrank_euclideanSpace_fin]
  let eIdx : Module.Free.ChooseBasisIndex ℤ Λ ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let B : Basis (Fin d) ℝ E := B₀.reindex eIdx
  have hΛ_span : Submodule.span ℤ (Set.range B) = Λ := by
    have hrange : Set.range B = Set.range B₀ := by
      simp [B, Basis.coe_reindex, Set.range_comp, eIdx.symm.surjective.range_eq]
    rw [hrange]
    exact b₀.ofZLatticeBasis_span ℝ Λ
  have h_nondeg : (innerₗ E).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · exact inner_self_eq_zero.mp (hx x)
    · exact inner_self_eq_zero.mp (hy y)
  let Bstar : Basis (Fin d) ℝ E := LinearMap.BilinForm.dualBasis (innerₗ E) h_nondeg B
  have hDual_span : dualLattice Λ = Submodule.span ℤ (Set.range Bstar) := by
    change LinearMap.BilinForm.dualSubmodule (innerₗ E) Λ = _
    rw [← hΛ_span]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) h_nondeg B
  have hdisc : DiscreteTopology (dualLattice Λ) := by
    rw [hDual_span]
    infer_instance
  have hlat : ∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ) := by
    intro _
    refine ⟨?_⟩
    rw [hDual_span]
    exact ZSpan.span_top Bstar
  have hcov : torusCovolume (dualLattice Λ) = (torusCovolume Λ)⁻¹ := by
    have : DiscreteTopology (dualLattice Λ) := hdisc
    have : IsZLattice ℝ (dualLattice Λ) := hlat
    let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    have he_vol : volume.real (ZSpan.fundamentalDomain e) = 1 := by
      rw [MeasureTheory.measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume)]
      simp only [Measure.real, e, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
    have hcovΛ : torusCovolume Λ = |e.det B| := by
      unfold torusCovolume
      have hfd : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain B) volume := by
        rw [← hΛ_span]
        exact ZSpan.isAddFundamentalDomain B volume
      rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hfd,
        ZSpan.measureReal_fundamentalDomain B volume e, he_vol, mul_one]
    have hcovDual : torusCovolume (dualLattice Λ) = |e.det Bstar| := by
      unfold torusCovolume
      have hfd : IsAddFundamentalDomain (dualLattice Λ) (ZSpan.fundamentalDomain Bstar) volume := by
        rw [hDual_span]
        exact ZSpan.isAddFundamentalDomain Bstar volume
      rw [ZLattice.covolume_eq_measure_fundamentalDomain (dualLattice Λ) volume hfd,
        ZSpan.measureReal_fundamentalDomain Bstar volume e, he_vol, mul_one]
    have hmat : Matrix.transpose (e.toMatrix Bstar) * (e.toMatrix B) = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply]
      have hsum : (∑ k : Fin d, e.toMatrix Bstar k i * e.toMatrix B k j) =
          (innerₗ E) (Bstar i) (B j) := by
        simp only [Basis.toMatrix_apply]
        have he_repr : ∀ (v : E) (k : Fin d), e.repr v k = v k := fun v k => by
          simp [e, EuclideanSpace.basisFun_repr]
        simp_rw [he_repr]
        rw [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hsum, LinearMap.BilinForm.apply_dualBasis_left h_nondeg B i j]
      simp [eq_comm]
    have hdet : (e.det Bstar) * (e.det B) = 1 := by
      have hd1 := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd1
      simpa [Basis.det_apply] using hd1
    rw [hcovDual, hcovΛ, ← abs_inv]
    congr 1
    exact eq_inv_of_mul_eq_one_left hdet
  exact ⟨hdisc, hlat, hcov⟩
