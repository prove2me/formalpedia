-- Prove2me | Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartanStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:38:17.13326+00:00
-- url     : https://prove2.me/theorems/76bd27af-b229-599c-9aa0-b54a7d98efc5
-- title:
--   Fock Vector Frame Change Same Cartan Statement
-- statement:
--   Definitions and structural lemmas for Fock Vector Frame Change Same Cartan Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorFrameChangeSameCartanStatement.lean

import Mathlib
import Definitions.hex_f1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartan
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift


