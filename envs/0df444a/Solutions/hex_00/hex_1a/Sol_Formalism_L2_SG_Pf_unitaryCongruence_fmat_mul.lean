-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.fmat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:27:11.852089+00:00
-- url     : https://prove2.me/submissions/2b257980-531f-43b6-aa3b-dd721cc7d825

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution (x y : I.Gf) : I.fmat (x * y) = I.fmat x * I.fmat y := rfl
end Formalism.L2.SG.Pf.unitaryCongruence
