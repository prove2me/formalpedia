-- Prove2me | Definitions.hex_95.hex_b5.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingCocone
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingCocone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:57:13.681077+00:00
-- url     : https://prove2.me/theorems/95b5f532-1fb0-59a3-a40a-83822e7814f8
-- title:
--   The algebraic closure of a finite field as a jointly surjective cocone over its finite Galois subextensions
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The finite Galois intermediate fields of $\bar k/k$, ordered by inclusion, form a diagram of commutative rings (`finishBase_ringDiagram k`).
--
--   - `TraceFormula.Glue.finishBase_ringCocone`: the cocone on this diagram with vertex $\bar k$ and legs the inclusions $L\to\bar k$.
--   - `TraceFormula.Glue.finishBase_ringCocone_surjective`: every element of $\bar k$ lies in the image of the leg of some finite Galois intermediate field $L$.
--
--   The file does not state that this cocone is a colimit.
--
--   **Formalization Note.** $k$ is in `Type`; $\bar k$ is `AlgebraicClosure k`; the index category is `FiniteGaloisIntermediateField k (AlgebraicClosure k)`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `finishBase_ringCocone`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.TraceFormula.Glue

variable (k : Type) [Field k] [Finite k]


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_ringCocone : Cocone (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) where
  pt := CommRingCat.of (AlgebraicClosure k)
  ι := { app := fun L ↦ CommRingCat.ofHom L.toIntermediateField.val.toRingHom
         naturality := by intro L M f; ext x; rfl }


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_ringCocone_surjective (x : AlgebraicClosure k) :
    ∃ L : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      ∃ y : L, (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k).ι.app L y = x := by
  obtain ⟨i, hi⟩ := WeilConjectures.TraceFormula.Glue.finishBase_index_covers k {x}
  have hx : x ∈ i.unop.toIntermediateField := hi x (by simp)
  exact ⟨i.unop, ⟨x, hx⟩, rfl⟩

end WeilConjectures.TraceFormula.Glue

end


