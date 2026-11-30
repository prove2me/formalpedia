-- Prove2me | solution 1 for BN.exists_nonneg_eigenvector_lambdaMax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:44.198516+00:00
-- url     : https://prove2.me/submissions/d2fd66d5-ac2e-41c9-8cda-691bf79f3c21

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Theorems.hex_e1.hex_b9.Thm_BN_mem_l2Sphere
import Theorems.hex_a4.hex_aa.Thm_BN_exists_nonneg_isMaxOn_dotProduct_mulVec
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply


section
set_option autoImplicit true
namespace BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
private lemma reApplyInnerSelf_eq_dotProduct_mulVec (hB : B.IsHermitian)
    (x : EuclideanSpace ℝ n) :
    (isSymmetric_toEuclideanLin_iff.mpr hB).toSelfAdjoint.1.reApplyInnerSelf x =
      ofLp x ⬝ᵥ B *ᵥ ofLp x := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have : (isSymmetric_toEuclideanLin_iff.mpr hB).toSelfAdjoint.1 x = B.toEuclideanLin x := rfl
  rw [this, EuclideanSpace.inner_eq_star_dotProduct]
  simp [ofLp_toLpLin, toLin'_apply]
end BN
end

set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hB : B.IsHermitian)
    (hnn : ∀ i j, 0 ≤ B i j) [Nonempty n] :
    ∃ u : n → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i ^ 2 = 1 ∧ B *ᵥ u = lambdaMax hB • u := by
  obtain ⟨u, hu, hu0, hmax⟩ := exists_nonneg_isMaxOn_dotProduct_mulVec hB hnn
  let hT := isSymmetric_toEuclideanLin_iff (A := B).mpr hB
  let T := hT.toSelfAdjoint
  let uE : EuclideanSpace ℝ n := toLp 2 u
  have hTfun : ∀ x, (T.1 : EuclideanSpace ℝ n → EuclideanSpace ℝ n) x = B.toEuclideanLin x :=
    fun _ => rfl
  have hRayEq : ∀ x, T.1.reApplyInnerSelf x = ofLp x ⬝ᵥ B *ᵥ ofLp x :=
    reApplyInnerSelf_eq_dotProduct_mulVec hB
  have huE_mem : uE ∈ sphere (0 : EuclideanSpace ℝ n) 1 := by
    rw [EuclideanSpace.sphere_zero_eq 1 (by exact zero_le_one), Set.mem_setOf]
    simpa [uE, l2Sphere] using hu
  have huE_norm : ‖uE‖ = 1 := mem_sphere_zero_iff_norm.mp huE_mem
  have huE_ne : uE ≠ 0 := by
    intro h
    simp [h] at huE_norm
  have hmaxE : IsMaxOn T.1.reApplyInnerSelf (sphere (0 : EuclideanSpace ℝ n) ‖uE‖) uE := by
    rw [huE_norm]
    refine isMaxOn_iff.mpr fun y hy => ?_
    have hy' : ofLp y ∈ l2Sphere := by
      rw [EuclideanSpace.sphere_zero_eq 1 (by exact zero_le_one), Set.mem_setOf] at hy
      simpa [l2Sphere] using hy
    have : ofLp y ⬝ᵥ B *ᵥ ofLp y ≤ u ⬝ᵥ B *ᵥ u := hmax hy'
    rwa [hRayEq, hRayEq, show ofLp uE = u from rfl]
  have hvec := T.prop.hasEigenvector_of_isMaxOn huE_ne hmaxE
  set μ : ℝ := ⨆ x : { x : EuclideanSpace ℝ n // x ≠ 0 }, T.1.rayleighQuotient x
  have hμ_ev : HasEigenvalue (B.toEuclideanLin : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) μ :=
    hasEigenvalue_of_hasEigenvector hvec
  have hμ_le : μ ≤ lambdaMax hB := by
    obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq finrank_euclideanSpace hμ_ev
    have hi' : hB.eigenvalues₀ i = μ := hi
    calc
      μ = hB.eigenvalues₀ i := hi'.symm
      _ ≤ hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := hB.eigenvalues₀_antitone (Fin.zero_le _)
      _ = lambdaMax hB := rfl
  have hlam_le : lambdaMax hB ≤ μ := by
    have hlam : HasEigenvalue
        (B.toEuclideanLin : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)
        (lambdaMax hB) :=
      hT.hasEigenvalue_eigenvalues finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hRay : T.1.rayleighQuotient v = lambdaMax hB := by
      unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
      rw [real_inner_comm, hTfun,
        inner_product_apply_eigenvector (T := B.toEuclideanLin) hv.apply_eq_smul]
      simp [mul_div_cancel_right₀ _ (pow_ne_zero (n := 2) (norm_ne_zero_iff.mpr hv0))]
    have hbdd : BddAbove (Set.range fun x : { x : EuclideanSpace ℝ n // x ≠ 0 } =>
        T.1.rayleighQuotient x) := by
      refine ⟨‖T.1‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (le_abs_self _).trans (T.1.rayleighQuotient_le_norm _)
    exact hRay.symm.trans_le (le_ciSup hbdd ⟨v, hv0⟩)
  have hμ : μ = lambdaMax hB := le_antisymm hμ_le hlam_le
  refine ⟨u, hu0, mem_l2Sphere.mp hu, ?_⟩
  have happly : (T.1 : EuclideanSpace ℝ n → EuclideanSpace ℝ n) uE = μ • uE :=
    hvec.apply_eq_smul
  have hlin : B.toEuclideanLin uE = lambdaMax hB • uE := by
    rw [← hTfun, happly, hμ]
  simpa [uE, ofLp_toLpLin, toLin'_apply] using congrArg ofLp hlin
end BN
