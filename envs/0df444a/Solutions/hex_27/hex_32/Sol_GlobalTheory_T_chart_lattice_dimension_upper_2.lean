-- Prove2me | solution 2 for GlobalTheory.T.chart_lattice_dimension_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:39:16.259608+00:00
-- url     : https://prove2.me/submissions/84ca3065-eba5-4f99-961d-0e4642c24fed

import Mathlib
import Definitions.hex_4e.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpper
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_e6.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KleimanInputUniverseZero
import Definitions.hex_f4.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpperStatement
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_CompanionTheory_NefSections_finrank_chartLatQ_nsmul_add_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (a b : K → ℤ), 1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → NefOnGenericDeg (mCoordIdeal y) a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (Module.finrank ℚ (chartLatQ y ((n : ℤ) • a + b) 1) : ℝ) ≤ ((genDeg (mCoordIdeal y) D a : ℝ) + ε) * (n : ℝ) ^ D / (D.factorial : ℝ) := by
  first | exact @GlobalTheory.CompanionTheory.NefSections.finrank_chartLatQ_nsmul_add_le | exact GlobalTheory.CompanionTheory.NefSections.finrank_chartLatQ_nsmul_add_le | (intros; apply GlobalTheory.CompanionTheory.NefSections.finrank_chartLatQ_nsmul_add_le <;> assumption)
end _root_.GlobalTheory.T
