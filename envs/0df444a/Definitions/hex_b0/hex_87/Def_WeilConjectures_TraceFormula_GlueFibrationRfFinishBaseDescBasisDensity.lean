-- Prove2me | Definitions.hex_b0.hex_87.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseDescBasisDensity
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseDescBasisDensity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:07:41.924707+00:00
-- url     : https://prove2.me/theorems/b0871e4f-50a3-5fda-9e83-9fd8533ab040
-- title:
--   The inclusion, into the étale schemes over the base change of an affine scheme to an algebraic closure of a finite field, of those descended from a finite Galois stage
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$ and $c\colon Y\to\operatorname{Spec}k$ a morphism of schemes, with base change $Y_{\bar k}$. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_geometricCone c` is the cone over its underlying diagram of schemes with vertex $Y_{\bar k}$. Suppose $Y$ affine. The set `Etale.ProLim.descB` of the cone consists of the étale schemes over $Y_{\bar k}$ obtained by base change from a quasi-compact quasi-separated étale scheme over some stage $Y\times_k\operatorname{Spec}L$.
--
--   The file contains one abbreviation.
--
--   - `TraceFormula.Glue.finishBase_descInclusion`: the inclusion functor of the full subcategory of étale schemes over $Y_{\bar k}$ defined by `descB (finishBase_geometricCone c)` into the category of étale schemes over $Y_{\bar k}$.
--
--   **Formalization Note.** $Y$ is in universe $0$, $k$ in `Type`. The compiled abbreviation does not carry the hypothesis that $Y$ is affine, which the file declares as a variable. The name of the bundle is that of the file it was cut from and is broader than its content: no density statement appears here. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsAffine Y]` is not a hypothesis of `finishBase_descInclusion`.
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
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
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
import Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
set_option autoImplicit false

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) [IsAffine Y]


abbrev _root_.WeilConjectures.TraceFormula.Glue.finishBase_descInclusion :
    ObjectProperty.FullSubcategory (WeilConjectures.Etale.ProLim.descB (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c)) ⥤ (WeilConjectures.Etale.geom c).Etale :=
  ObjectProperty.ι (WeilConjectures.Etale.ProLim.descB (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c))

end WeilConjectures.TraceFormula.Glue

end


