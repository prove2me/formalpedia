-- Prove2me | Definitions.hex_f2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondFlatMapUnipotentStabilizerTranslateScalarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondFlatMapUnipotentStabilizerTranslateScalarStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T14:01:00.359678+00:00
-- url     : https://prove2.me/theorems/f2d7cc47-2c85-522d-b37a-87f7253b4cfc
-- title:
--   Second Flat Map Unipotent Stabilizer Translate Scalar Statement
-- statement:
--   Definitions and structural lemmas for Second Flat Map Unipotent Stabilizer Translate Scalar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SecondFlatMapUnipotentStabilizerTranslateScalarStatement.lean

import Mathlib
import Definitions.hex_b7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondFlatMapUnipotentStabilizerTranslateScalar
import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.FinPl


