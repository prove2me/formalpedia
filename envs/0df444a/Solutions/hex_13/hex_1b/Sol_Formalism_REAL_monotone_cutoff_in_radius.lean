-- Prove2me | solution 1 for Formalism.REAL.monotone_cutoff_in_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:36:15.088699+00:00
-- url     : https://prove2.me/submissions/c406ea8d-70ab-43d3-92d6-aae1c364e570

import Definitions.hex_d9.hex_19.Def_Formalism_RealPlaceAnalysis_SmoothVectorGrowthBound
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_d7.hex_69.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CasComm
import Definitions.hex_6e.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SmoothOnGroupSum
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Theorems.hex_47.hex_2f.Thm_Formalism_REAL_antitone_cutoff_profile

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ENNReal
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.REAL
theorem _root_.solution {t : ℝ} (ht : 0 ≤ t) : Monotone (fun N : ℕ => radialCutoff ((N : ℝ) + 1) t) := by
  intro N M h
  unfold radialCutoff
  apply antitone_cutoff_profile
  have h1 : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact div_le_div_of_nonneg_left ht (by positivity) h1
end Formalism.REAL
