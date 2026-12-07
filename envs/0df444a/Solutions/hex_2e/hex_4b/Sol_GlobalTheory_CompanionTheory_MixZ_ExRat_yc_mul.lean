-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.ExRat.yc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:15.091641+00:00
-- url     : https://prove2.me/submissions/624974c2-5ab4-4a7c-8d05-034ee32d9329

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_0b.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianO1PullbackFubiniStudyMetric
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_c0.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExists
import Theorems.hex_3c.hex_2b.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_fnI_pullRatio
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ExRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ MP ℤ m n)
namespace GlobalTheory.CompanionTheory.MixZ.ExRat
theorem _root_.solution (c c' : ∀ k, Bk n k) (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c) (hc' : genericPoint X ∈ i ⁻¹ᵁ mchart c')
    (k : Fin (m + 1)) (j : Bk n k) : yc i c hc ⟨k, j⟩ = yc i c hc ⟨k, c' k⟩ * yc i c' hc' ⟨k, j⟩ := by
  have h : genericPoint X ∈ i ⁻¹ᵁ (mchart c ⊓ mchart c') := ⟨hc, hc'⟩
  have e₁ : (mchart c ⊓ mchart c') ≤ prB n k ⁻¹ᵁ chart ℤ (n k) (c k) := inf_le_left.trans (mchart_le c k)
  have e₂ : (mchart c ⊓ mchart c') ≤ prB n k ⁻¹ᵁ chart ℤ (n k) (c' k) := inf_le_right.trans (mchart_le c' k)
  rw [← fnI_pullRatio i c hc inf_le_left h k e₁, ← fnI_pullRatio i c hc inf_le_left h k e₁,
    ← fnI_pullRatio i c' hc' inf_le_right h k e₂, ← map_mul, pullRatio_mul_pullRatio]
end GlobalTheory.CompanionTheory.MixZ.ExRat
