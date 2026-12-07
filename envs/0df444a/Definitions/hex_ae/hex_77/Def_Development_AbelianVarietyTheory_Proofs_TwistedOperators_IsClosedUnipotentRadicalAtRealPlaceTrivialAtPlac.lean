-- Prove2me | Definitions.hex_ae.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlac
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlac
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:16:05.986083+00:00
-- url     : https://prove2.me/theorems/ae77053f-d702-555f-a685-82d5a908cc16
-- title:
--   Is Closed Unipotent Radical At Real Place Trivial At Plac
-- statement:
--   Definitions and structural lemmas for Is Closed Unipotent Radical At Real Place Trivial At Plac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlac.lean

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FibreAtTau
end GlobalTheory.FibreAtTau


