-- Prove2me | solution 1 for GlobalTheory.GalTheta.Period.Hf_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:46.734632+00:00
-- url     : https://prove2.me/submissions/2614ee61-c4db-44c1-b2f8-0e8b9611b165

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_ea.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCombPeriodicTwiceLevel
import Theorems.hex_fd.hex_54.Thm_GlobalTheory_GalTheta_Hf_nsmul_left
import Theorems.hex_c6.hex_3d.Thm_GlobalTheory_GalTheta_Hf_nsmul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.GalTheta GlobalTheory.GalTheta.Period
variable (D : D7) (T : Tor D) {N N' : ℕ}
namespace GlobalTheory.GalTheta.Period
theorem _root_.solution (m : ℕ) (y l : VC D N N') : Hf D T y ((2 * m) • l) = 2 * Hf D T (m • y) l := by
  rw [Hf_nsmul_right, Hf_nsmul_left]; push_cast; ring
end GlobalTheory.GalTheta.Period
