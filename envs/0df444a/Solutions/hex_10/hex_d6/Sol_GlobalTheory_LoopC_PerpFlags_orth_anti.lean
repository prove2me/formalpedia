-- Prove2me | solution 1 for GlobalTheory.LoopC.PerpFlags.orth_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:32:18.762325+00:00
-- url     : https://prove2.me/submissions/f9d34197-f3ce-42fa-8971-a5ff739e604c

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthTransversalFlagsInfIsotropicEqBot
import Theorems.hex_8b.hex_d9.Thm_GlobalTheory_LoopC_PerpFlags_mem_orth
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PerpFlags
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.PerpFlags
theorem _root_.solution {U U' : Submodule E S.V} (h : U ≤ U') : orth S U' ≤ orth S U := fun v hv =>
  (mem_orth _ _).2 fun x hx => (mem_orth _ _).1 hv x (h hx)
end GlobalTheory.LoopC.PerpFlags
