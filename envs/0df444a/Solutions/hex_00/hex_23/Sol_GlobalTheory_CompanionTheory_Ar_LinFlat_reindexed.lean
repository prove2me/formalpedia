-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LinFlat.reindexed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:28.981917+00:00
-- url     : https://prove2.me/submissions/216e27f3-fbc0-4077-a062-c25014a63b65

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_0c.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantBoundStatement
import Definitions.hex_f6.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPeriodLinearAlgebra
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_22.hex_45.Thm_GlobalTheory_T_riemann_form_period_determinant
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LinFlat
open Matrix
open scoped ComplexOrder
local notation "HF" => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm
namespace GlobalTheory.CompanionTheory.Ar.LinFlat
theorem _root_.solution {p q : ℕ} (A : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ)
    (B : Matrix (Fin q) (Fin p ⊕ Fin q) ℂ) (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (H₁ : Matrix (Fin p) (Fin p) ℂ) (H₂ : Matrix (Fin q) (Fin q) ℂ)
    (h₁ : H₁.PosDef) (h₂ : H₂.PosDef) (hS : S.det ≠ 0)
    (hrel : Aᵀ * H₁ * A.map star - (Bᵀ * H₂ * B.map star)ᵀ = (2 * Complex.I) • S) :
    A * ((Sᵀ)⁻¹ * Bᵀ) = 0 ∧ A.rank = p ∧ ((Sᵀ)⁻¹ * Bᵀ).rank = q := by
  let e : Fin q ⊕ Fin p ≃ Fin p ⊕ Fin q := Equiv.sumComm _ _
  have hrel' : (A.submatrix id e)ᵀ * H₁ * (A.submatrix id e).map star -
      ((B.submatrix id e)ᵀ * H₂ * (B.submatrix id e).map star)ᵀ =
      (2 * Complex.I) • S.submatrix e e := by
    ext m n
    have := congrFun (congrFun hrel (e m)) (e n)
    simpa [Matrix.mul_apply] using this
  have hdet : (S.submatrix e e).det ≠ 0 := by
    rwa [Matrix.det_submatrix_equiv_self]
  obtain ⟨t₁, t₂, t₃, -⟩ := GlobalTheory.T.riemann_form_period_determinant p q (A.submatrix id e) (B.submatrix id e)
    (S.submatrix e e) H₁ H₂ h₁ h₂ hdet hrel'
  have hG : ((S.submatrix e e)ᵀ)⁻¹ * (B.submatrix id e)ᵀ = ((Sᵀ)⁻¹ * Bᵀ).submatrix e id := by
    rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix, Matrix.inv_submatrix_equiv,
      Matrix.submatrix_mul_equiv]
  rw [hG] at t₁ t₃
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv] at t₁
    simpa using t₁
  · have := Matrix.rank_submatrix A (Equiv.refl _) e
    simpa [t₂] using this.symm
  · have := Matrix.rank_submatrix ((Sᵀ)⁻¹ * Bᵀ) e (Equiv.refl _)
    simpa [t₃] using this.symm
end GlobalTheory.CompanionTheory.Ar.LinFlat
