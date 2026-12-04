-- Prove2me | Definitions.hex_74.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentCutUnitaryPointStabilizesLatticesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentCutUnitaryPointStabilizesLatticesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:49:13.062484+00:00
-- url     : https://prove2.me/theorems/74819d82-7db2-577b-8d36-b207ed7e1b25
-- title:
--   Idempotent Cut Unitary Point Stabilizes Lattices Statement
-- statement:
--   Definitions and structural lemmas for Idempotent Cut Unitary Point Stabilizes Lattices Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentCutUnitaryPointStabilizesLatticesStatement.lean

import Mathlib
import Definitions.hex_eb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentCutUnitaryPointStabilizesLattices
import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicUnitaryProdLocalPointsMulLatticeStab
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


