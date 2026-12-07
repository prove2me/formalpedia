-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.CycleRat.mem_ptIdeal_iff_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:58.593401+00:00
-- url     : https://prove2.me/submissions/85a3bbb2-62e8-4277-bece-bbd054082f6d

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_82.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPointIdealIffEvalCoordsZero
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_5a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticone
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
import Definitions.hex_fd.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinimalPrimesMap
import Definitions.hex_78.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRational
import Theorems.hex_82.hex_09.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_ptCoord_chart_ne_zero
import Theorems.hex_34.hex_f1.Thm_GlobalTheory_CompanionTheory_MPDict_mem_ptIdeal_iff_aeval_ptCoord
import Theorems.hex_90.hex_8e.Thm_GlobalTheory_CompanionTheory_MixZ_FnForm_aeval_ptCoord_eq_mul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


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
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime divSupp multAt)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.CycleRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {X : Scheme.{0}} [IsIntegral X] {i : X ⟶ MP ℤ m n}
variable (c : ∀ k, Bk n k)
namespace GlobalTheory.CompanionTheory.MixZ.CycleRat
theorem _root_.solution {x : MP ℤ m n} (hx : x ∈ mchart c) {s : Pol n} {a : Fin (m + 1) → ℕ}
    (hs : IsMultiHomog s a) :
    s ∈ ptIdeal x ↔ ((MP ℤ m n).evaluation (mchart c) x hx).hom (dehomog c s) = 0 := by
  rw [mem_ptIdeal_iff_aeval_ptCoord m n x s a hs, FnForm.aeval_ptCoord_eq_mul c x hx hs, mul_eq_zero]
  refine or_iff_right ?_
  exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (ptCoord_chart_ne_zero c x hx k)
end GlobalTheory.CompanionTheory.MixZ.CycleRat
