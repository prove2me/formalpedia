-- Prove2me | Definitions.hex_7a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilDoublingFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilDoublingFactorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:48:37.109003+00:00
-- url     : https://prove2.me/theorems/7a694596-331c-54f7-b9bd-a246b9725ce7
-- title:
--   Seesaw Weil Doubling Factor Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Weil Doubling Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilDoublingFactorStatement.lean

import Mathlib
import Definitions.hex_d9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilDoublingFactor
import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


