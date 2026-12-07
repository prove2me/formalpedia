-- Prove2me | Definitions.hex_c9.hex_6a.Def_WeilConjectures_CurveTrace_PerfectZModScalarUnitNaturality
-- name    : WeilConjectures_CurveTrace_PerfectZModScalarUnitNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:35.224556+00:00
-- url     : https://prove2.me/theorems/c96ac878-fab2-593b-9366-d2fa47b73ca7
-- title:
--   For $m\mid n$, the maps from $\mathbb Z/n$-modules to their extensions of scalars to $\mathbb Z/m$ form a natural transformation of functors to abelian groups
-- statement:
--   Let $m$ divide $n$. For a $\mathbb Z/n$-module $N$, `zmodScalarExtensionUnit h N` is the morphism of abelian groups from $N$ to its extension of scalars along the reduction $\mathbb Z/n\to\mathbb Z/m$, underlying the unit of the adjunction between extension and restriction of scalars.
--
--   The file contains one definition.
--
--   - `zmodScalarExtensionUnitNat`: the natural transformation from the forgetful functor from $\mathbb Z/n$-modules to abelian groups, to the composite of extension of scalars to $\mathbb Z/m$ and the forgetful functor from $\mathbb Z/m$-modules to abelian groups, with components `zmodScalarExtensionUnit h N`.
--
--   **Formalization Note.** Modules and abelian groups are in universe $1$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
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
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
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
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_e2.hex_fb.Def_WeilConjectures_CurveTrace_PerfectZModScalarCokernel
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n)

def _root_.WeilConjectures.CurveTrace.zmodScalarExtensionUnitNat :
    forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ⟶
      ModuleCat.extendScalars (ZMod.castHom h (ZMod m)) ⋙
        forget₂ (ModuleCat.{1} (ZMod m)) Ab.{1} where
  app N := WeilConjectures.CurveTrace.zmodScalarExtensionUnit h N
  naturality N P f := by
    have hh := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).congr_map
      ((ModuleCat.extendRestrictScalarsAdj (ZMod.castHom h (ZMod m))).unit.naturality f)
    simp only [Functor.map_comp, Functor.id_map, Functor.comp_map] at hh
    exact hh

end WeilConjectures.CurveTrace

end


