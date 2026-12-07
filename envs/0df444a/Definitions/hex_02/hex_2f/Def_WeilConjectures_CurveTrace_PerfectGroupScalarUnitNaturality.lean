-- Prove2me | Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:07:47.106481+00:00
-- url     : https://prove2.me/theorems/022f5a27-f1b8-5af2-96a5-feba8c44886f
-- title:
--   For $m\mid n$ and a monoid $G$, the maps from $(\mathbb Z/n)[G]$-modules to their extensions of scalars to $(\mathbb Z/m)[G]$ form a natural transformation of functors to abelian groups
-- statement:
--   Let $m$ divide $n$ and $G$ be a monoid. `GroupScalarChange.extendScalars` is extension of scalars from $(\mathbb Z/n)[G]$-modules to $(\mathbb Z/m)[G]$-modules along the reduction; `moduleUnderlyingIso` and `extendUnderlyingIso` identify the abelian group underlying a $(\mathbb Z/n)[G]$-module, respectively its extension of scalars, with that underlying its $\mathbb Z/n$-module, respectively the extension of scalars of the latter to $\mathbb Z/m$.
--
--   - `GroupScalarChange.groupScalarUnitNat`: the natural transformation from the forgetful functor from $(\mathbb Z/n)[G]$-modules to abelian groups, to `extendScalars` followed by the forgetful functor from $(\mathbb Z/m)[G]$-modules to abelian groups, obtained from `zmodScalarExtensionUnitNat` through these identifications.
--   - `GroupScalarChange.groupScalarUnitNat_target`: for a module $N$, its component at $N$ followed by `extendUnderlyingIso` at $N$ equals `moduleUnderlyingIso` at $N$ followed by `zmodScalarExtensionUnit` of the $\mathbb Z/n$-module of $N$.
--   - `GroupScalarChange.groupScalarUnitNat_complex`: for a complex $K$ of $(\mathbb Z/n)[G]$-modules of an arbitrary shape, the morphism induced termwise by `groupScalarUnitNat` on $K$ is `groupScalarComplexUnit h G K`.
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
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
import Definitions.hex_0a.hex_95.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplexCokernel
import Definitions.hex_2a.hex_14.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
import Definitions.hex_e2.hex_fb.Def_WeilConjectures_CurveTrace_PerfectZModScalarCokernel
import Definitions.hex_c9.hex_6a.Def_WeilConjectures_CurveTrace_PerfectZModScalarUnitNaturality
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupScalarChange

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) (G : Type) [Monoid G]

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat :
    forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1} ⟶
      WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m)) ⋙
        forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1} :=
  (WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G).hom ≫
    Functor.whiskerLeft (WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G) (WeilConjectures.CurveTrace.zmodScalarExtensionUnitNat h) ≫
      (WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso (ZMod n) G (ZMod m) (ZMod.castHom h (ZMod m))).inv

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_target (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) :
    (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G).app N ≫
      (WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso (ZMod n) G (ZMod m) (ZMod.castHom h (ZMod m))).hom.app N =
    (WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G).hom.app N ≫
      WeilConjectures.CurveTrace.zmodScalarExtensionUnit h ((WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).obj N) := by
  let e := (WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso (ZMod n) G (ZMod m) (ZMod.castHom h (ZMod m))).app N
  change (((WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G).hom.app N ≫
    WeilConjectures.CurveTrace.zmodScalarExtensionUnit h ((WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).obj N) ≫
      e.inv) ≫ e.hom) = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_complex {I : Type*} {c : ComplexShape I}
    (K : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) c) :
    (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G) c).app K = WeilConjectures.CurveTrace.GroupScalarChange.groupScalarComplexUnit h G K := by
  rfl

end WeilConjectures.CurveTrace.GroupScalarChange

end


