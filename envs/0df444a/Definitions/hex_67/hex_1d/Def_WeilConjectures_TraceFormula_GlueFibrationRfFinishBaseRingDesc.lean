-- Prove2me | Definitions.hex_67.hex_1d.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDesc
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDesc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:00.580702+00:00
-- url     : https://prove2.me/theorems/671dbea3-1a33-5394-a64f-77b97dd88141
-- title:
--   The map from the colimit of the finite Galois subextensions of a finite field to its algebraic closure, on elements
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The finite Galois intermediate fields of $\bar k/k$ form a diagram of commutative rings (`finishBase_ringDiagram k`), with a cocone of vertex $\bar k$ given by the inclusions (`finishBase_ringCocone k`); the cocone induces a ring map from the colimit of the diagram to $\bar k$.
--
--   The file proves one statement.
--
--   - `TraceFormula.Glue.finishBase_ringDesc_apply`: for a finite Galois intermediate field $L$ and $a\in L$, the induced map sends the image of $a$ in the colimit to $a$, viewed in $\bar k$.
--
--   **Formalization Note.** $k$ is in `Type`. The colimit is taken in commutative rings.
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
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Glue

variable (k : Type) [Field k] [Finite k]


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_apply (i : FiniteGaloisIntermediateField k (AlgebraicClosure k))
    (a : i) :
    (colimit.desc (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k))
      ((colimit.ι (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) i) a) =
        (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k).ι.app i a := by
  exact ConcreteCategory.congr_hom (colimit.ι_desc (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k) i) a

end WeilConjectures.TraceFormula.Glue

end


