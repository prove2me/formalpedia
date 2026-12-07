-- Prove2me | Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:28.727395+00:00
-- url     : https://prove2.me/theorems/75022614-a95b-5808-858b-7f0ef1cf0e7d
-- title:
--   The directed system of finite subextensions of an algebraic closure
-- statement:
--   For a field $k$, `finishBase_ringDiagram` is the functor from finite Galois subextensions of $\bar k/k$ (ordered by inclusion) to commutative rings, used to write $\bar k$ as a filtered colimit.
-- source:
--   SGA 4½, Rapport, 1.3–1.4; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Category.Ring.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The directed system of finite subextensions of an algebraic closure -/

noncomputable section
open CategoryTheory
namespace WeilConjectures.TraceFormula.Glue
variable (k : Type) [Field k] [Finite k]

def finishBase_ringDiagram : FiniteGaloisIntermediateField k (AlgebraicClosure k) ⥤ CommRingCat where
  obj L := CommRingCat.of L
  map {L M} h := CommRingCat.ofHom
    (IntermediateField.inclusion (show L.toIntermediateField ≤ M.toIntermediateField from leOfHom h)).toRingHom
  map_id L := by ext x; rfl
  map_comp f g := by ext x; rfl
end WeilConjectures.TraceFormula.Glue


