-- Prove2me | Definitions.hex_9f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorRightIntertwinesHeisenbergDerivativeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorRightIntertwinesHeisenbergDerivativeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T17:49:49.003377+00:00
-- url     : https://prove2.me/theorems/9f37aa9c-5df4-58a8-819c-8b18d4f7d488
-- title:
--   Weil Operator Right Intertwines Heisenberg Derivative Statement
-- statement:
--   Definitions and structural lemmas for Weil Operator Right Intertwines Heisenberg Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilOperatorRightIntertwinesHeisenbergDerivativeStatement.lean

import Mathlib
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorRightIntertwinesHeisenbergDerivative
import Mathlib
import Definitions.hex_57.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DOpDef
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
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
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
open GlobalTheory.HeisOrbit


