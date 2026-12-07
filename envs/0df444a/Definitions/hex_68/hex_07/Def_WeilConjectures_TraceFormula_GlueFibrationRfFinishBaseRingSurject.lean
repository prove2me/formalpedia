-- Prove2me | Definitions.hex_68.hex_07.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingSurject
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingSurject
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:30.520391+00:00
-- url     : https://prove2.me/theorems/68077029-1f1b-580d-8983-190565607c8f
-- title:
--   The map from the colimit of the finite Galois subextensions of a finite field to its algebraic closure is surjective
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The finite Galois intermediate fields of $\bar k/k$ form a diagram of commutative rings (`finishBase_ringDiagram k`) with a cocone of vertex $\bar k$ (`finishBase_ringCocone k`); applying $\operatorname{Spec}$ gives a diagram of schemes (`finishBase_specDiagram k`) with a cone of vertex $\operatorname{Spec}\bar k$ (`finishBase_specCone k`).
--
--   The file proves one statement.
--
--   - `TraceFormula.Glue.finishBase_ringDesc_surjective`: the ring map from the colimit of the diagram to $\bar k$ induced by the cocone is surjective.
--
--   **Formalization Note.** $k$ is in `Type`; the colimit is taken in commutative rings.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Filtered.Basic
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

variable (k : Type) [Field k] [Finite k]


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_surjective :
    Function.Surjective (colimit.desc (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k)) := by
  intro x
  obtain ⟨i, a, ha⟩ := WeilConjectures.TraceFormula.Glue.finishBase_ringCocone_surjective k x
  refine ⟨colimit.ι (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) i a, ?_⟩
  exact (WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_apply k i a).trans ha

end WeilConjectures.TraceFormula.Glue

end


