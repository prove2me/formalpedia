-- Prove2me | Definitions.hex_ea.hex_f1.Def_WeilConjectures_CurveTrace_PerfectZModScalarComplexCokernel
-- name    : WeilConjectures_CurveTrace_PerfectZModScalarComplexCokernel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:54:34.950492+00:00
-- url     : https://prove2.me/theorems/eaf1e3ba-64b6-56ca-b3ff-886f09974df7
-- title:
--   For $m\mid n$ and a complex of $\mathbb Z/n$-modules, the map to its termwise extension of scalars to $\mathbb Z/m$ is a cokernel of multiplication by $m$ on the underlying complex of abelian groups
-- statement:
--   Let $m$ divide $n$ and let $K$ be a complex of $\mathbb Z/n$-modules, of an arbitrary shape. Write $K_{\mathrm{ab}}$ for its underlying complex of abelian groups and $K_m$ for the complex of abelian groups underlying the termwise extension of scalars of $K$ along the reduction $\mathbb Z/n\to\mathbb Z/m$.
--
--   - `zmodScalarComplexUnit`: the morphism of complexes $K_{\mathrm{ab}}\to K_m$ whose components are the units `zmodScalarExtensionUnit`.
--   - `zmodScalarComplexUnit_condition`: multiplication by $m$ on $K_{\mathrm{ab}}$ followed by this morphism is zero.
--   - `zmodScalarComplexUnitIsCokernel`: this morphism, with the relation above, is a cokernel of multiplication by $m$ on $K_{\mathrm{ab}}$, in the category of complexes of abelian groups.
--   - `zmodScalarComplexCokernelIso`: the resulting isomorphism between the cokernel of multiplication by $m$ on $K_{\mathrm{ab}}$ and $K_m$.
--   - `zmodScalarComplexCokernelIso_projection`: the projection to the cokernel followed by this isomorphism is `zmodScalarComplexUnit`.
--
--   **Formalization Note.** Modules and abelian groups are in universe $1$; the index type and shape of the complex are arbitrary.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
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
import Definitions.hex_c9.hex_6a.Def_WeilConjectures_CurveTrace_PerfectZModScalarUnitNaturality
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) {I : Type*} {c : ComplexShape I}
  (K : HomologicalComplex (ModuleCat.{1} (ZMod n)) c)

def _root_.WeilConjectures.CurveTrace.zmodScalarComplexUnit :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj K ⟶
      ((ModuleCat.extendScalars (ZMod.castHom h (ZMod m)) ⋙
        forget₂ (ModuleCat.{1} (ZMod m)) Ab.{1}).mapHomologicalComplex c).obj K :=
  (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.zmodScalarExtensionUnitNat h) c).app K

theorem _root_.WeilConjectures.CurveTrace.zmodScalarComplexUnit_condition :
    (m • 𝟙 (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj K)) ≫
      WeilConjectures.CurveTrace.zmodScalarComplexUnit h K = 0 := by
  ext i : 1
  exact WeilConjectures.CurveTrace.zmodScalarExtensionUnit_condition h (K.X i)

def _root_.WeilConjectures.CurveTrace.zmodScalarComplexUnitIsCokernel :
    IsColimit (CokernelCofork.ofπ (WeilConjectures.CurveTrace.zmodScalarComplexUnit h K)
      (WeilConjectures.CurveTrace.zmodScalarComplexUnit_condition h K)) := by
  apply HomologicalComplex.isColimitOfEval
  intro i
  exact (CokernelCofork.isColimitMapCoconeEquiv
    (CokernelCofork.ofπ (WeilConjectures.CurveTrace.zmodScalarComplexUnit h K) (WeilConjectures.CurveTrace.zmodScalarComplexUnit_condition h K))
    (HomologicalComplex.eval Ab.{1} c i)).symm (WeilConjectures.CurveTrace.zmodScalarExtensionUnitIsCokernel h (K.X i))

def _root_.WeilConjectures.CurveTrace.zmodScalarComplexCokernelIso :
    cokernel (m • 𝟙 (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj K)) ≅
      ((ModuleCat.extendScalars (ZMod.castHom h (ZMod m)) ⋙
        forget₂ (ModuleCat.{1} (ZMod m)) Ab.{1}).mapHomologicalComplex c).obj K :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (WeilConjectures.CurveTrace.zmodScalarComplexUnitIsCokernel h K)

theorem _root_.WeilConjectures.CurveTrace.zmodScalarComplexCokernelIso_projection :
    cokernel.π (m • 𝟙 (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj K)) ≫
      (WeilConjectures.CurveTrace.zmodScalarComplexCokernelIso h K).hom = WeilConjectures.CurveTrace.zmodScalarComplexUnit h K :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel _) (WeilConjectures.CurveTrace.zmodScalarComplexUnitIsCokernel h K) WalkingParallelPair.one

end WeilConjectures.CurveTrace

end


