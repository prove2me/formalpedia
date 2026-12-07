-- Prove2me | Definitions.hex_5e.hex_52.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingInject
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingInject
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:31.462911+00:00
-- url     : https://prove2.me/theorems/5e522f24-6f7e-54e1-907b-bf96795feca1
-- title:
--   The map from the colimit of the finite Galois subextensions of a finite field to its algebraic closure is injective
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The finite Galois intermediate fields of $\bar k/k$ form a diagram of commutative rings (`finishBase_ringDiagram k`) with a cocone of vertex $\bar k$ (`finishBase_ringCocone k`); applying $\operatorname{Spec}$ gives a diagram of schemes (`finishBase_specDiagram k`) with a cone of vertex $\operatorname{Spec}\bar k$ (`finishBase_specCone k`).
--
--   The file proves one statement.
--
--   - `TraceFormula.Glue.finishBase_ringDesc_injective`: the ring map from the colimit of the diagram to $\bar k$ induced by the cocone is injective.
--
--   **Formalization Note.** $k$ is in `Type`; the colimit is taken in commutative rings.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Definitions.hex_95.hex_b5.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingCocone
import Definitions.hex_67.hex_1d.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDesc
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Finite k]


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_injective :
    Function.Injective (colimit.desc (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k)) := by
  intro x y h
  obtain ⟨i, a, rfl⟩ := Concrete.colimit_exists_rep (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) x
  obtain ⟨j, b, rfl⟩ := Concrete.colimit_exists_rep (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) y
  change i.toIntermediateField at a
  change j.toIntermediateField at b
  rw [WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_apply k i a, WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_apply k j b] at h
  change (a : AlgebraicClosure k) = (b : AlgebraicClosure k) at h
  apply Concrete.colimit_rep_eq_of_exists (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k)
  refine ⟨i ⊔ j, homOfLE le_sup_left, homOfLE le_sup_right, ?_⟩
  apply Subtype.ext
  exact h

end WeilConjectures.TraceFormula.Glue

end


