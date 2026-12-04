-- Prove2me | Definitions.hex_a2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowGen1POfSteps
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowGen1POfSteps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:23:08.195234+00:00
-- url     : https://prove2.me/theorems/a2913532-a133-5c10-9a4c-07c6b1c60861
-- title:
--   Row Gen1 POf Steps
-- statement:
--   Definitions and structural lemmas for Row Gen1 POf Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RowGen1POfSteps.lean

import Mathlib
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_66.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenericTermsPointsAgreeGroupSumsCorankOne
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
open Formalism.L2.SG.Pf
namespace GlobalTheory.Core.One
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Core.One


