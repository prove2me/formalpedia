-- Prove2me | Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:00:54.010929+00:00
-- url     : https://prove2.me/theorems/435129d8-9e4f-59f0-8332-37f1203dfa5e
-- title:
--   For a morphism $X\to Y$ of schemes over a finite field $k$, the fibre product $X\times_YY_{\bar k}$ is the limit of the base changes of $X$ to the finite Galois subextensions of $\bar k/k$
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, and $c\colon Y\to\operatorname{Spec}k$, $g\colon X\to Y$ morphisms of schemes. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_geometricCone c` is the limit cone over its underlying diagram of schemes with vertex $Y_{\bar k}$.
--
--   - `TraceFormula.Glue.finishBase_totalEtaleSystem`: the diagram of étale schemes over $X$ obtained by base change of `finishBase_etaleSystem c` along $g$ (an abbreviation).
--   - `TraceFormula.Glue.finishBase_totalCone`: the cone over its underlying diagram of schemes obtained by base change of `finishBase_geometricCone c` along $g$, with vertex $X\times_YY_{\bar k}$.
--   - `TraceFormula.Glue.finishBase_totalCone_isLimit`: it is a limit cone.
--   - `TraceFormula.Glue.finishBase_totalCone_over`: for every index $i$, the leg of this cone at $i$ followed by the structure morphism to $X$ of the étale scheme at $i$ is the first projection $X\times_YY_{\bar k}\to X$.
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
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_f8.hex_3a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullLimit
import Definitions.hex_2e.hex_42.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullOver
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y)


abbrev _root_.WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem := WeilConjectures.Etale.ProLim.bcSys g (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_totalCone : Cone (WeilConjectures.Etale.ProLim.Ed (WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g)) :=
  WeilConjectures.Etale.ProLim.bcCone (cD := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) g (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)
    (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_totalCone_isLimit : IsLimit (WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g) :=
  WeilConjectures.Etale.ProLim.isLimitBcCone (cD := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) g (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)
    (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c)
    (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_isLimit c)


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_totalCone_over (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) :
    (WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g).π.app i ≫ ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj i).hom =
      pullback.fst g (pullback.fst c (WeilConjectures.Etale.toBase k)) :=
  WeilConjectures.Etale.ProLim.bcCone_hp (cD := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) g (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)
    (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c) i

end WeilConjectures.TraceFormula.Glue

end


