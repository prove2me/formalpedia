-- Prove2me | Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:59:35.732155+00:00
-- url     : https://prove2.me/theorems/6f2b1a9d-2795-5f0c-b420-5ecf181dcd58
-- title:
--   For a scheme over a finite field, the diagram of its base changes to the finite Galois subextensions of an algebraic closure, with the cone from its base change to the algebraic closure
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$ and $c\colon Y\to\operatorname{Spec}k$ a morphism of schemes. The diagram `finishBase_etaleDiagram k` sends a finite Galois subextension $L$ of $\bar k/k$ to $\operatorname{Spec}L$ as an étale scheme over $\operatorname{Spec}k$, and `finishBase_siteCone k` is the cone over its underlying diagram of schemes with vertex $\operatorname{Spec}\bar k$.
--
--   - `TraceFormula.Glue.finishBase_etaleSystem`: the diagram of étale schemes over $Y$ obtained by base change along $c$ (`Etale.ProLim.bcSys`), with values $Y\times_k\operatorname{Spec}L$ (an abbreviation).
--   - `TraceFormula.Glue.finishBase_geometricCone`: the cone over the underlying diagram of schemes of `finishBase_etaleSystem c` obtained by base change of `finishBase_siteCone k` (`Etale.ProLim.bcCone`), using that each leg of that cone lies over $\operatorname{Spec}\bar k\to\operatorname{Spec}k$.
--
--   **Formalization Note.** $Y$ is in universe $0$, $k$ in `Type`. The file does not state that `finishBase_geometricCone` is a limit cone.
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
import Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_8b.hex_9b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteCone
import Definitions.hex_77.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}} (c : Y ⟶ Spec (.of k))


abbrev _root_.WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem := WeilConjectures.Etale.ProLim.bcSys c (WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_geometricCone : Cone (WeilConjectures.Etale.ProLim.Ed (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)) :=
  WeilConjectures.Etale.ProLim.bcCone (cD := WeilConjectures.TraceFormula.Glue.finishBase_siteCone k) c (WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k) (WeilConjectures.Etale.toBase k)
    (WeilConjectures.TraceFormula.Glue.finishBase_siteCone_over k)

end WeilConjectures.TraceFormula.Glue

end


