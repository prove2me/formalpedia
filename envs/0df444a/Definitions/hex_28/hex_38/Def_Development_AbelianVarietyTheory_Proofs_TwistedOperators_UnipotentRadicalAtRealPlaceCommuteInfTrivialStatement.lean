-- Prove2me | Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalAtRealPlaceCommuteInfTrivialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalAtRealPlaceCommuteInfTrivialStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:43:12.898253+00:00
-- url     : https://prove2.me/theorems/28382b5b-184f-591e-99b7-33d63f8cc7b4
-- title:
--   Unipotent Radical At Real Place Commute Inf Trivial Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Radical At Real Place Commute Inf Trivial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalAtRealPlaceCommuteInfTrivialStatement.lean

import Mathlib
import Definitions.hex_fe.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalAtRealPlaceCommuteInfTrivial
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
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


