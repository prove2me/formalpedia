-- Prove2me | Definitions.hex_8f.hex_fa.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitAction
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarUnitAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:30:45.771281+00:00
-- url     : https://prove2.me/theorems/8ffa94eb-597d-5b0a-9526-1382fc2ab55e
-- title:
--   For $m\mid n$, the map from a $(\mathbb Z/n)[G]$-module to its extension of scalars to $(\mathbb Z/m)[G]$ commutes with multiplication by the elements of $G$
-- statement:
--   Let $m$ divide $n$ and $G$ be a monoid. `GroupScalarChange.extendScalars` is extension of scalars from $(\mathbb Z/n)[G]$-modules to $(\mathbb Z/m)[G]$-modules along the reduction, and `groupScalarUnitNat h G` is the natural transformation from a $(\mathbb Z/n)[G]$-module to its extension of scalars, on underlying abelian groups; for a complex $K$ of $(\mathbb Z/n)[G]$-modules, `groupScalarComplexUnit h G K` is the corresponding morphism of complexes of abelian groups.
--
--   - `GroupScalarChange.groupScalarUnitValue`: for a $(\mathbb Z/n)[G]$-module $N$ and $x\in N$, the image of $x$ under the component of `groupScalarUnitNat` at $N$, as an element of the extension of scalars of $N$ (an abbreviation).
--   - `GroupScalarChange.groupScalarUnitNat_action`: for $g\in G$ and $x\in N$, the value at $g\cdot x$ is $g$ times the value at $x$, where $g$ denotes the corresponding basis elements of the two group algebras.
--
--   **Formalization Note.** $G$ is in `Type`, modules in universe $1$; $G$ is only a monoid.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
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
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_88.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarActionFactors
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_2a.hex_14.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
import Definitions.hex_e2.hex_fb.Def_WeilConjectures_CurveTrace_PerfectZModScalarCokernel
import Definitions.hex_c9.hex_6a.Def_WeilConjectures_CurveTrace_PerfectZModScalarUnitNaturality
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.GroupScalarChange

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G]

abbrev _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) (x : N) :
    (WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).obj N :=
  (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G).app N x

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_action (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G))
    (g : G) (x : N) :
    WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) • x) =
      (MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod m) G) • WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N x := by
  let A := (WeilConjectures.CurveTrace.GroupScalarChange.modulesToActions (ZMod n) G).functor.obj N
  let B := ((ModuleCat.extendScalars (ZMod.castHom h (ZMod m))).mapAction G).obj A
  let e := (WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso (ZMod n) G (ZMod m) (ZMod.castHom h (ZMod m))).app N
  have hu (y : N) : e.hom (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N y) =
      WeilConjectures.CurveTrace.zmodScalarExtensionUnit h A.V ((WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G).hom.app N y) :=
    ConcreteCategory.congr_hom (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_target h G N) y
  apply e.addCommGroupIsoToAddEquiv.injective
  change e.hom (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) • x)) =
    e.hom ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod m) G) • WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N x)
  rw [hu, WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso_action]
  have ht := WeilConjectures.CurveTrace.GroupScalarChange.actionModuleUnderlyingIso_action (ZMod m) G B g (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N x)
  change e.hom ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod m) G) • WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N x) =
    (B.ρ g).hom (e.hom (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitValue h G N x)) at ht
  rw [ht, hu]
  exact ConcreteCategory.congr_hom ((WeilConjectures.CurveTrace.zmodScalarExtensionUnitNat h).naturality (A.ρ g))
    ((WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G).hom.app N x)

end WeilConjectures.CurveTrace.GroupScalarChange

end


