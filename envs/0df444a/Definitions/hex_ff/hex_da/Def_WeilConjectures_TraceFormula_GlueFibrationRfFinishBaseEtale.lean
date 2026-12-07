-- Prove2me | Definitions.hex_ff.hex_da.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseEtale
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:06.873433+00:00
-- url     : https://prove2.me/theorems/ffda2c1e-1d00-524a-a6d4-26d0f4fef63a
-- title:
--   Finite extensions of finite fields are étale
-- statement:
--   If $k$ is a finite field and $L/k$ a finite field extension, then $L$ is an étale $k$-algebra.
-- source:
--   Standard (finite extensions of a perfect field are separable). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite extensions of finite fields are étale -/

noncomputable section
namespace WeilConjectures.TraceFormula.Glue

theorem finishBase_finite_extension_etale (k L : Type) [Field k] [Finite k]
    [Field L] [Algebra k L] [FiniteDimensional k L] : Algebra.Etale k L := by
  letI : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  letI : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  letI : Module.FinitePresentation k L := Module.finitePresentation_of_finite k L
  exact ⟨inferInstance, inferInstance⟩
end WeilConjectures.TraceFormula.Glue


