-- Prove2me | Definitions.hex_2e.hex_42.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullOver
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullOver
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:07:50.660717+00:00
-- url     : https://prove2.me/theorems/2e42dbf0-ec1b-553f-8818-6cc2241889f3
-- title:
--   The legs of the cone from the base change of a scheme to an algebraic closure of a finite field to its base changes to finite Galois subextensions lie over the projection to the scheme
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$ and $c\colon Y\to\operatorname{Spec}k$ a morphism of schemes, with base change $Y_{\bar k}$. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_geometricCone c` is the cone over its underlying diagram of schemes with vertex $Y_{\bar k}$.
--
--   The file contains one theorem.
--
--   - `TraceFormula.Glue.finishBase_geometricCone_over`: for every index $i$, the leg of `finishBase_geometricCone c` at $i$ followed by the structure morphism to $Y$ of the étale scheme of `finishBase_etaleSystem c` at $i$ is the projection $Y_{\bar k}\to Y$.
--
--   **Formalization Note.** $Y$ is in universe $0$, $k$ in `Type`. No hypothesis on $Y$ or $c$ is made.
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


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) :
    (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c).π.app i ≫ ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).hom =
      pullback.fst c (WeilConjectures.Etale.toBase k) :=
  WeilConjectures.Etale.ProLim.bcCone_hp (cD := WeilConjectures.TraceFormula.Glue.finishBase_siteCone k) c (WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k) (WeilConjectures.Etale.toBase k)
    (WeilConjectures.TraceFormula.Glue.finishBase_siteCone_over k) i

end WeilConjectures.TraceFormula.Glue

end


