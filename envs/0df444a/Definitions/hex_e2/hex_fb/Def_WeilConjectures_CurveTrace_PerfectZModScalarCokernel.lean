-- Prove2me | Definitions.hex_e2.hex_fb.Def_WeilConjectures_CurveTrace_PerfectZModScalarCokernel
-- name    : WeilConjectures_CurveTrace_PerfectZModScalarCokernel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:49.773288+00:00
-- url     : https://prove2.me/theorems/e2fbe965-542b-4bed-93a9-e98f0d1a465d
-- title:
--   For $m\mid n$ and a $\mathbb Z/n$-module $N$, the map from $N$ to its extension of scalars to $\mathbb Z/m$ is a cokernel of multiplication by $m$ on $N$
-- statement:
--   Let $m$ divide $n$, let $N$ be a $\mathbb Z/n$-module, and let $N_m$ be the extension of scalars of $N$ along the reduction $\mathbb Z/n\to\mathbb Z/m$, a $\mathbb Z/m$-module.
--
--   - `zmodScalarExtensionUnit`: the morphism of abelian groups $N\to N_m$ underlying the unit of the adjunction between extension and restriction of scalars.
--   - `zmodScalarExtensionUnit_condition`: multiplication by $m$ on $N$ followed by this morphism is zero.
--   - `zmodScalarExtensionUnit_epi`: this morphism is an epimorphism of abelian groups. Registered as an instance.
--   - `zmodScalarExtensionUnitIsCokernel`: this morphism, with the relation above, is a cokernel of multiplication by $m$ on the abelian group underlying $N$.
--
--   **Formalization Note.** Modules and abelian groups are in universe $1$; the cokernel property is stated as a colimit cocone in the category of abelian groups.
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
import Definitions.hex_42.hex_75.Def_WeilConjectures_CurveTrace_PerfectZModScalarTensorQuotient
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) (N : ModuleCat.{1} (ZMod n))

def _root_.WeilConjectures.CurveTrace.zmodScalarExtensionUnit :
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).obj N ⟶
      (forget₂ (ModuleCat.{1} (ZMod m)) Ab.{1}).obj
        ((ModuleCat.extendScalars (ZMod.castHom h (ZMod m))).obj N) :=
  AddCommGrpCat.ofHom
    (((ModuleCat.extendRestrictScalarsAdj (ZMod.castHom h (ZMod m))).unit.app N).hom.toAddMonoidHom)

theorem _root_.WeilConjectures.CurveTrace.zmodScalarExtensionUnit_condition :
    (m • 𝟙 ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).obj N)) ≫
      WeilConjectures.CurveTrace.zmodScalarExtensionUnit h N = 0 := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  ext x
  change N at x
  change (1 : ZMod m) ⊗ₜ[ZMod n] (m • x) = 0
  exact (WeilConjectures.CurveTrace.zmodScalarTensorUnit_eq_zero_iff h N (m • x)).2 ⟨x, rfl⟩

instance _root_.WeilConjectures.CurveTrace.zmodScalarExtensionUnit_epi : Epi (WeilConjectures.CurveTrace.zmodScalarExtensionUnit h N) := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact WeilConjectures.CurveTrace.zmodScalarTensorUnit_surjective h N

def _root_.WeilConjectures.CurveTrace.zmodScalarExtensionUnitIsCokernel :
    IsColimit (CokernelCofork.ofπ (WeilConjectures.CurveTrace.zmodScalarExtensionUnit h N)
      (WeilConjectures.CurveTrace.zmodScalarExtensionUnit_condition h N)) := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  let S := ShortComplex.mk
    (m • 𝟙 ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).obj N))
    (WeilConjectures.CurveTrace.zmodScalarExtensionUnit h N) (WeilConjectures.CurveTrace.zmodScalarExtensionUnit_condition h N)
  have he : S.Exact := by
    apply S.ab_exact_iff.2
    intro x hx
    change N at x
    obtain ⟨y, hy⟩ := (WeilConjectures.CurveTrace.zmodScalarTensorUnit_eq_zero_iff h N x).1 hx
    exact ⟨y, hy⟩
  exact he.gIsCokernel

end WeilConjectures.CurveTrace

end


