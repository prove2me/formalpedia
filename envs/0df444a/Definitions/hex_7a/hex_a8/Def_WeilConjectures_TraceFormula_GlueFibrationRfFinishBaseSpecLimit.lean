-- Prove2me | Definitions.hex_7a.hex_a8.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecLimit
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:36.595889+00:00
-- url     : https://prove2.me/theorems/7aa85778-eae3-5374-aa70-3e366eefae18
-- title:
--   If the algebraic closure is the colimit of the finite Galois subextensions, its spectrum is the limit of their spectra
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The finite Galois intermediate fields of $\bar k/k$ form a diagram of commutative rings (`finishBase_ringDiagram k`) with a cocone of vertex $\bar k$ (`finishBase_ringCocone k`); applying $\operatorname{Spec}$ gives a diagram of schemes (`finishBase_specDiagram k`) with a cone of vertex $\operatorname{Spec}\bar k$ (`finishBase_specCone k`).
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.finishBase_specCone_limit_of_ringColimit`: if the cocone of rings is a colimit, then the cone of schemes with vertex $\operatorname{Spec}\bar k$ is a limit.
--
--   **Formalization Note.** It uses that $\operatorname{Spec}$ sends colimits of rings to limits of schemes. The hypothesis is an argument of the definition; the file does not prove it. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `finishBase_specCone_limit_of_ringColimit`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_95.hex_b5.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingCocone
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
import Definitions.hex_1f.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

variable (k : Type) [Field k] [Finite k]


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_specCone_limit_of_ringColimit (h : IsColimit (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k)) :
    IsLimit (WeilConjectures.TraceFormula.Glue.finishBase_specCone k) :=
  isLimitOfPreserves Scheme.Spec h.op

end WeilConjectures.TraceFormula.Glue

end


