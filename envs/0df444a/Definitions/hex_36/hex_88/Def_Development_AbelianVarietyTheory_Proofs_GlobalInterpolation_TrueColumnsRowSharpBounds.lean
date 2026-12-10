-- Prove2me | Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueColumnsRowSharpBounds
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueColumnsRowSharpBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T09:58:26.712232+00:00
-- url     : https://prove2.me/theorems/368844ed-e4d7-521d-ba70-27a4ee805d55
-- title:
--   True Columns Row Sharp Bounds
-- statement:
--   Definitions and structural lemmas for True Columns Row Sharp Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueColumnsRowSharpBounds.lean

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SharpBoundStabilityLatticeColumnChain
import Definitions.hex_a6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColumnWeightTwisted
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChainsStatement
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
namespace GlobalTheory.LvT.Built.TrueCols
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}
end GlobalTheory.LvT.Built.TrueCols


