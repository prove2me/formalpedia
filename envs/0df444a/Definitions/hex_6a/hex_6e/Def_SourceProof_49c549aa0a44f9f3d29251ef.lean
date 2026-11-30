-- Prove2me | Definitions.hex_6a.hex_6e.Def_SourceProof_49c549aa0a44f9f3d29251ef
-- name    : SourceProof_49c549aa0a44f9f3d29251ef
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T18:57:30.852277+00:00
-- url     : https://prove2.me/theorems/6a6ef0bf-e25b-438c-972e-2ef6a5d4f4fe
-- title:
--   StochLean source theorem: StochLean.pointAtomicPart_le
-- statement:
--   The point-atomic component of a measure is bounded above by the original measure.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/ForMathlib/MeasureTheory/PointAtomicDecomposition.lean#L44-L45

import Definitions.hex_41.hex_12.Def_StochLean_ForMathlib_MeasureTheory_PointAtomicDecomposition_F001

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # The point-atomic and point-diffuse parts of an s-finite measure

The countable set of positive-mass singletons is intrinsic. Restriction to it
and to its complement gives the decomposition. On general measurable spaces,
having no point atoms is not asserted to exclude all nonsingleton atoms.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace StochLean

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]

omit [MeasurableSingletonClass T] in
theorem _root_.Prove2MeSourceProof.h_49c549aa0a44f9f3d29251ef (μ : Measure T) : pointAtomicPart μ ≤ μ := Measure.restrict_le_self
end StochLean


