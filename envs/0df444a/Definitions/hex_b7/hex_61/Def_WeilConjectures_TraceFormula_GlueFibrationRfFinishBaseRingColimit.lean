-- Prove2me | Definitions.hex_b7.hex_61.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingColimit
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingColimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:20.168589+00:00
-- url     : https://prove2.me/theorems/b761a329-1d45-5a3c-b767-f143e8a9ac9a
-- title:
--   An algebraic closure of a finite field is the colimit, in commutative rings, of the diagram of its finite Galois subextensions
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The diagram `finishBase_ringDiagram k` sends a finite Galois subextension $L$ of $\bar k/k$ to the ring $L$ and an inclusion $L\subseteq M$ to the inclusion of rings. The cocone `finishBase_ringCocone k` on this diagram has vertex $\bar k$ and legs the inclusions $L\to\bar k$.
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.finishBase_ringCocone_isColimit`: the cocone `finishBase_ringCocone k` is a colimit cocone in the category of commutative rings. It follows from the injectivity and surjectivity of the ring map from the colimit to $\bar k$ (`finishBase_ringDesc_injective`, `finishBase_ringDesc_surjective`).
--
--   **Formalization Note.** $k$ is in `Type` and $\bar k$ is Mathlib's `AlgebraicClosure k`; the diagram is indexed by `FiniteGaloisIntermediateField k (AlgebraicClosure k)`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Definitions.hex_95.hex_b5.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingCocone
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
import Definitions.hex_5e.hex_52.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingInject
import Definitions.hex_68.hex_07.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingSurject
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Glue

variable (k : Type) [Field k] [Finite k]


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_ringCocone_isColimit : IsColimit (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k) := by
  haveI : IsIso (colimit.desc (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_injective k, WeilConjectures.TraceFormula.Glue.finishBase_ringDesc_surjective k⟩
  have hcol : Nonempty (IsColimit (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k)) := by
    rw [(colimit.isColimit (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k)).nonempty_isColimit_iff_isIso_desc]
    change IsIso (colimit.desc (WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k) (WeilConjectures.TraceFormula.Glue.finishBase_ringCocone k))
    infer_instance
  exact hcol.some

end WeilConjectures.TraceFormula.Glue

end


