-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.PolBound.posLog_le_of_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:17.450468+00:00
-- url     : https://prove2.me/submissions/101742e4-9bbb-4592-8605-0923cb17d5da

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_83.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDescentEstimate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.PolBound
namespace GlobalTheory.BigTop.Fun.PolBound
theorem _root_.solution {y B : ℝ} (hy : Real.log y ≤ B) (hB : 0 ≤ B) : Real.posLog y ≤ B := by
  unfold Real.posLog; exact max_le hB hy
end GlobalTheory.BigTop.Fun.PolBound
