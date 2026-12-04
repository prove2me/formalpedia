-- Prove2me | Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmpQNotEqAmpG
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmpQNotEqAmpG
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:08:44.087599+00:00
-- url     : https://prove2.me/theorems/8be8f3e8-b548-503c-8c4f-b89d4e0c8b48
-- title:
--   Amp QNot Eq Amp G
-- statement:
--   Definitions and structural lemmas for Amp QNot Eq Amp G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AmpQNotEqAmpG.lean

import Mathlib
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna Formalism.L2.SG.Pf.MainEqLoc Formalism.L2.SG.Pf.MainEqFam GlobalTheory.SnFam GlobalTheory.Core.One
namespace GlobalTheory.Core.One
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Core.One


