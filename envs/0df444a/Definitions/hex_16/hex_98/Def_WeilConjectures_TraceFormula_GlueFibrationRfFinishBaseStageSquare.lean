-- Prove2me | Definitions.hex_16.hex_98.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageSquare
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:12:16.674515+00:00
-- url     : https://prove2.me/theorems/169890de-e6e7-52df-ab12-74562cc7a9a9
-- title:
--   For a morphism of schemes over a finite field, the square formed by its base changes to a finite Galois subextension of an algebraic closure is cartesian
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, and $c\colon Y\to\operatorname{Spec}k$, $g\colon X\to Y$ morphisms of schemes. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_totalEtaleSystem c g` is its base change along $g$, a diagram of étale schemes over $X$. Let $i$ be an index, corresponding to a subextension $L$.
--
--   - `TraceFormula.Glue.finishBase_fibreStageMap`: the morphism from the scheme underlying `finishBase_totalEtaleSystem c g` at $i$ to the scheme underlying `finishBase_etaleSystem c` at $i$, that is $X\times_k\operatorname{Spec}L\to Y\times_k\operatorname{Spec}L$, given by the first projection of the fibre product.
--   - `TraceFormula.Glue.finishBase_fibreStageSquare`: the square formed by the structure morphism to $X$ of the first scheme, `finishBase_fibreStageMap`, the morphism $g$ and the structure morphism to $Y$ of the second scheme is cartesian.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. No hypothesis on $c$ or $g$ is made.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (i : WeilConjectures.TraceFormula.Glue.finishBase_index k)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap :
    ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj i).left ⟶ ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left :=
  pullback.fst ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).hom g


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_fibreStageSquare :
    IsPullback ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj i).hom (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i)
      g ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).hom :=
  (IsPullback.of_hasPullback ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).hom g).flip

end WeilConjectures.TraceFormula.Glue

end


