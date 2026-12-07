-- Prove2me | Definitions.hex_9c.hex_b5.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexAction
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarComplexAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:50:57.849493+00:00
-- url     : https://prove2.me/theorems/9cb55bee-c829-58e0-a817-7552479796d3
-- title:
--   For $m\mid n$, the map from a complex of $(\mathbb Z/n)[G]$-modules to its extension of scalars to $(\mathbb Z/m)[G]$ commutes with multiplication by the elements of $G$
-- statement:
--   Let $m$ divide $n$, $G$ a monoid, and $K$ a complex of $(\mathbb Z/n)[G]$-modules of an arbitrary shape. Let `groupScalarComplexUnit h G K` be the morphism, on underlying complexes of abelian groups, from $K$ to its termwise extension of scalars to $(\mathbb Z/m)[G]$, and `complexGroupAction` multiplication by an element of $G$ on the underlying complex of abelian groups of a complex of modules over a group algebra.
--
--   The file contains one theorem.
--
--   - `GroupScalarChange.groupScalarComplexUnit_action`: for $g\in G$, `groupScalarComplexUnit` followed by multiplication by $g$ on the extension of scalars equals multiplication by $g$ on $K$ followed by `groupScalarComplexUnit`.
--
--   **Formalization Note.** $G$ is in `Type`, modules in universe $1$; the index type and shape of the complex are arbitrary; $G$ is only a monoid.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_0a.hex_95.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexCokernel
import Definitions.hex_8f.hex_fa.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitAction
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
import Definitions.hex_32.hex_a9.Def_WeilConjectures_CurveTrace_PerfectLiftComplexGroupAction
set_option autoImplicit false

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupScalarChange

set_option backward.isDefEq.respectTransparency false

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G]
  {I : Type*} {c : ComplexShape I}
  (K : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) c)

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit_action (g : G) :
    WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h G K ≫
        WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod m) G
          (((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).mapHomologicalComplex c).obj K) g =
      WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod n) G K g ≫ WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h G K := by
  rw [← WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_complex]
  ext i x
  change (K.X i) at x
  exact (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_action h G (K.X i) g x).symm

end WeilConjectures.CurveTrace.GroupScalarChange

end


