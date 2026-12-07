-- Prove2me | Definitions.hex_1f.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:01.957697+00:00
-- url     : https://prove2.me/theorems/1fe4b4dd-a0f0-5e51-9d46-28277518d2f7
-- title:
--   The spectra of the finite Galois subextensions of a field, as a diagram of schemes with a cone from the spectrum of the algebraic closure
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$.
--
--   - `TraceFormula.Glue.finishBase_specDiagram`: the diagram of schemes $L\mapsto\operatorname{Spec}L$ indexed by the opposite of the ordered set of finite Galois intermediate fields of $\bar k/k$.
--   - `TraceFormula.Glue.finishBase_specCone`: the cone on this diagram with vertex $\operatorname{Spec}\bar k$ and legs induced by the inclusions $L\subset\bar k$.
--
--   The file does not state that this cone is a limit.
--
--   **Formalization Note.** $k$ is in `Type`; the index category is `finishBase_index k`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is a hypothesis of no declaration of the file.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_95.hex_b5.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingCocone
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

variable (k : Type) [Field k] [Finite k]


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_specDiagram : WeilConjectures.TraceFormula.Glue.finishBase_index k ⥤ Scheme :=
  (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k).op ⋙ Scheme.Spec


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_specCone : Cone (WeilConjectures.TraceFormula.Glue.finishBase_specDiagram k) :=
  Scheme.Spec.mapCone (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k).op

end WeilConjectures.TraceFormula.Glue

end


