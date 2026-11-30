-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.lower_bound_key_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:59.873532+00:00
-- url     : https://prove2.me/submissions/a7c6e628-6686-496b-930e-9128040234a9

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_30.hex_85.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CutoffCoefficientsBoundStatement
import Definitions.hex_6c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerHeightIdentityExpansionStatement
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousPowerSumDecompositionStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_69.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialRemainderBoundStatement
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestHeightBound
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_95.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Top_TestRest_Sg_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution (K f m x L C h R : ℝ) (hK : 0 < K) (hf : 1 ≤ f) (hm : 1 ≤ m)
    (h1 : -(C * f * m * L) * K ≤ h - x * (f * (K * m)) + R) (l : ℝ) (h2 : h ≤ K * (f * (m / 2 * l)))
    (h3 : |R| ≤ 1.6 * K) : x ≤ C * L + l / 2 + 1.6 := by
  have hR : R ≤ 1.6 * K := (le_abs_self R).trans h3
  have hfm : 1 ≤ f * m := by nlinarith
  have hP : 0 < f * (K * m) := mul_pos (by linarith) (mul_pos hK (by linarith))
  have hKfm : K ≤ K * (f * m) := by nlinarith
  have key : x * (f * (K * m)) ≤ (C * L + l / 2 + 1.6) * (f * (K * m)) := by
    nlinarith
  exact le_of_mul_le_mul_right key hP
end GlobalTheory.CompanionTheory.Ar.Top
