-- Prove2me | Definitions.hex_24.hex_45.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecActual
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecActual
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:36.925647+00:00
-- url     : https://prove2.me/theorems/24451fec-25ad-5321-b2ec-7e5d65294951
-- title:
--   The spectrum of an algebraic closure of a finite field is the limit of the spectra of its finite Galois subextensions
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The cone `finishBase_specCone k` has vertex $\operatorname{Spec}\bar k$ and legs the morphisms $\operatorname{Spec}\bar k\to\operatorname{Spec}L$ induced by the inclusions $L\subset\bar k$, for $L$ running over the finite Galois subextensions of $\bar k/k$.
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.finishBase_specCone_isLimit`: the cone `finishBase_specCone k` is a limit cone. It is obtained from `finishBase_specCone_limit_of_ringColimit` and from the colimit property `finishBase_ringCocone_isColimit` of the corresponding cocone of rings.
--
--   **Formalization Note.** $k$ is in `Type` and $\bar k$ is Mathlib's `AlgebraicClosure k`. The limit is taken in the category of schemes, for the diagram `finishBase_specDiagram` defined in another bundle.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_b7.hex_61.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingColimit
import Definitions.hex_1f.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
import Definitions.hex_7a.hex_a8.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecLimit
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

variable (k : Type) [Field k] [Finite k]


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_specCone_isLimit : IsLimit (WeilConjectures.TraceFormula.Glue.finishBase_specCone k) :=
  WeilConjectures.TraceFormula.Glue.finishBase_specCone_limit_of_ringColimit k (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone_isColimit k)

end WeilConjectures.TraceFormula.Glue

end


