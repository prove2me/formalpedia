-- Prove2me | Definitions.hex_b7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjWeilDatumExchangedPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjWeilDatumExchangedPairStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:19.561481+00:00
-- url     : https://prove2.me/theorems/b72ab916-5f74-55a4-af94-5e23be19f6c8
-- title:
--   Exists Conj Weil Datum Exchanged Pair Statement
-- statement:
--   Definitions and structural lemmas for Exists Conj Weil Datum Exchanged Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsConjWeilDatumExchangedPairStatement.lean

import Mathlib
import Definitions.hex_ee.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjWeilDatumExchangedPair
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


