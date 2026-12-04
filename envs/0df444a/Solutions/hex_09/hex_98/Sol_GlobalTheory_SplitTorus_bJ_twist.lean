-- Prove2me | solution 1 for GlobalTheory.SplitTorus.bJ_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:48.754787+00:00
-- url     : https://prove2.me/submissions/8d39e2b4-0b05-4756-b829-ef335d77b0dc

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_56.hex_fd.Thm_GlobalTheory_SplitTorus_jm_conjTranspose
import Theorems.hex_23.hex_14.Thm_GlobalTheory_SplitTorus_jm_jm_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.SplitTorus
theorem _root_.solution (c : ℂ) (e y : Fin n → ℂ) :
    bJ ε (c • (Jm ε *ᵥ e)) (Jm ε *ᵥ y) = star c * bJ ε e y := by
  rw [bJ, bJ, jm_jm_mulVec, star_smul, smul_dotProduct, star_mulVec, jm_conjTranspose,
    ← dotProduct_mulVec, smul_eq_mul]
end GlobalTheory.SplitTorus
