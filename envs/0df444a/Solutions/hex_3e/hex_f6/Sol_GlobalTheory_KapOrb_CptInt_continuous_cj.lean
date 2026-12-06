-- Prove2me | solution 1 for GlobalTheory.KapOrb.CptInt.continuous_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:24:20.860666+00:00
-- url     : https://prove2.me/submissions/c47ece21-7255-4843-9579-b920a5d9a5f6

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCommutingEqMulNormOneTorus
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersIffBoundedEntriesStatement
import Definitions.hex_ed.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralMatrixIffBoundedPowers
import Definitions.hex_41.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartCentralizerIffTorusIntegralUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb GlobalTheory.KapOrb.CptInt
open GlobalTheory.UnitLemma
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.KapOrb.CptInt
theorem _root_.solution (w : Pl E) : Continuous (cj w) := by
  unfold cj
  split_ifs with hc
  · exact hc.choose_spec.1
  · exact continuous_id
end GlobalTheory.KapOrb.CptInt
