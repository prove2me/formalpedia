-- Prove2me | Definitions.hex_5a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneDblIffSum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneDblIffSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:03.422042+00:00
-- url     : https://prove2.me/theorems/5aae5485-41d6-568e-a02d-c19b2ff56497
-- title:
--   One Dbl Iff Sum
-- statement:
--   Definitions and structural lemmas for One Dbl Iff Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OneDblIffSum.lean

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_56.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuotIntPosOne
import Definitions.hex_3e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearPositionMiddleVertex
import Definitions.hex_fa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeToPositionOneIsPositionOne
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilSourceActionAndSmooth
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralParabolicUnfolding
import Definitions.hex_28.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSelfDualOfHasConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)
namespace GlobalTheory.PosOne
end GlobalTheory.PosOne


