-- Prove2me | Definitions.hex_8b.hex_9b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteCone
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:54:28.06268+00:00
-- url     : https://prove2.me/theorems/8b9bc9ef-e12e-5f16-86a7-a8074f38fd57
-- title:
--   The spectrum of an algebraic closure of a finite field as a limit cone over the schemes underlying the diagram of étale schemes $\operatorname{Spec}L$, $L$ finite Galois, compatibly with the base
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The diagram `finishBase_etaleDiagram k` sends a finite Galois subextension $L$ of $\bar k/k$ to $\operatorname{Spec}L$ as an étale scheme over $\operatorname{Spec}k$, and `Etale.ProLim.Ed` of it is the underlying diagram of schemes. The cone `finishBase_specCone k` has vertex $\operatorname{Spec}\bar k$.
--
--   - `TraceFormula.Glue.finishBase_siteCone`: the cone `finishBase_specCone k`, regarded as a cone over `Ed` of `finishBase_etaleDiagram k`.
--   - `TraceFormula.Glue.finishBase_siteCone_isLimit`: it is a limit cone; this is `finishBase_specCone_isLimit k`.
--   - `TraceFormula.Glue.finishBase_siteCone_over`: for every index $i$, the leg of the cone at $i$ followed by the structure morphism of the étale scheme at $i$ is the morphism $\operatorname{Spec}\bar k\to\operatorname{Spec}k$ (`Etale.toBase k`).
--
--   **Formalization Note.** $k$ is in `Type` and $\bar k$ is Mathlib's `AlgebraicClosure k`. The first two declarations restate earlier ones through a definitional identification of the two diagrams.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_95.hex_b5.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingCocone
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
import Definitions.hex_24.hex_45.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecActual
import Definitions.hex_1f.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
import Definitions.hex_77.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Finite k]


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_siteCone : Cone (WeilConjectures.Etale.ProLim.Ed (WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k)) := WeilConjectures.TraceFormula.Glue.finishBase_specCone k


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_siteCone_isLimit : IsLimit (WeilConjectures.TraceFormula.Glue.finishBase_siteCone k) := WeilConjectures.TraceFormula.Glue.finishBase_specCone_isLimit k


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_siteCone_over (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) :
    (WeilConjectures.TraceFormula.Glue.finishBase_siteCone k).π.app i ≫ ((WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k).obj i).hom = WeilConjectures.Etale.toBase k := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  erw [← Spec.map_comp]
  congr 1

end WeilConjectures.TraceFormula.Glue

end


