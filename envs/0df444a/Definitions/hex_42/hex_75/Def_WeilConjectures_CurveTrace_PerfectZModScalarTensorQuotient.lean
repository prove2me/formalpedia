-- Prove2me | Definitions.hex_42.hex_75.Def_WeilConjectures_CurveTrace_PerfectZModScalarTensorQuotient
-- name    : WeilConjectures_CurveTrace_PerfectZModScalarTensorQuotient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:56.338358+00:00
-- url     : https://prove2.me/theorems/42757d74-706f-53b9-be1d-af506b55243f
-- title:
--   For $m\mid n$, tensoring a $\mathbb Z/n$-module with $\mathbb Z/m$ is isomorphic to the quotient by $m$
-- statement:
--   Let $m\mid n$ be natural numbers; $\mathbb Z/m$ is a $\mathbb Z/n$-algebra through reduction. Let $N$ be a $\mathbb Z/n$-module.
--
--   - `zmodScalarQuotientLinearEquiv`: the $\mathbb Z/n$-linear isomorphism $(\mathbb Z/n)/(m)\cong\mathbb Z/m$.
--   - `zmodScalarTensorQuotientEquiv`: the $\mathbb Z/n$-linear isomorphism $\mathbb Z/m\otimes_{\mathbb Z/n}N\cong N/mN$.
--   - `zmodScalarTensorQuotientEquiv_one_tmul`: it sends $1\otimes x$ to the class of $x$.
--   - `zmodScalarTensorUnit_surjective`: the map $x\mapsto1\otimes x$ from $N$ to $\mathbb Z/m\otimes_{\mathbb Z/n}N$ is surjective.
--   - `zmodScalarTensorUnit_eq_zero_iff`: $1\otimes x=0$ if and only if $x=m\cdot y$ for some $y\in N$.
--
--   **Formalization Note.** $N/mN$ is Mathlib's `QuotSMulTop (m : ZMod n) N`. The algebra structure on $\mathbb Z/m$ is introduced inside each statement.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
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
import Definitions.hex_c1.hex_95.Def_WeilConjectures_CurveTrace_PerfectZModScalarQuotientRing
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct Pointwise

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n)

def _root_.WeilConjectures.CurveTrace.zmodScalarQuotientLinearEquiv :
    letI := (ZMod.castHom h (ZMod m)).toAlgebra
    (ZMod n ⧸ Ideal.span {(m : ZMod n)}) ≃ₗ[ZMod n] ZMod m := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  exact { (WeilConjectures.CurveTrace.zmodScalarQuotientRingEquiv h).toAddEquiv with
    map_smul' := ZMod.map_smul (WeilConjectures.CurveTrace.zmodScalarQuotientRingEquiv h).toAddMonoidHom }

variable (N : Type*) [AddCommGroup N] [Module (ZMod n) N]

def _root_.WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv :
    letI := (ZMod.castHom h (ZMod m)).toAlgebra
    (ZMod m ⊗[ZMod n] N) ≃ₗ[ZMod n] QuotSMulTop (m : ZMod n) N := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  exact TensorProduct.congr (WeilConjectures.CurveTrace.zmodScalarQuotientLinearEquiv h).symm
      (LinearEquiv.refl (ZMod n) N) ≪≫ₗ
    (QuotSMulTop.equivQuotTensor (m : ZMod n) N).symm

theorem _root_.WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv_one_tmul (x : N) :
    letI := (ZMod.castHom h (ZMod m)).toAlgebra
    WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv h N (1 ⊗ₜ[ZMod n] x) =
      (Submodule.Quotient.mk x : QuotSMulTop (m : ZMod n) N) := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  have he : (WeilConjectures.CurveTrace.zmodScalarQuotientLinearEquiv h).symm 1 = 1 :=
    (WeilConjectures.CurveTrace.zmodScalarQuotientRingEquiv h).symm.map_one
  simp only [WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, he]
  apply (QuotSMulTop.equivQuotTensor (m : ZMod n) N).injective
  simp only [LinearEquiv.apply_symm_apply]
  rfl

theorem _root_.WeilConjectures.CurveTrace.zmodScalarTensorUnit_surjective :
    letI := (ZMod.castHom h (ZMod m)).toAlgebra
    Function.Surjective (fun x : N => (1 : ZMod m) ⊗ₜ[ZMod n] x) := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  intro t
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective
    ((m : ZMod n) • (⊤ : Submodule (ZMod n) N)) (WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv h N t)
  refine ⟨x, (WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv h N).injective ?_⟩
  rw [WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv_one_tmul]
  exact hx

theorem _root_.WeilConjectures.CurveTrace.zmodScalarTensorUnit_eq_zero_iff (x : N) :
    letI := (ZMod.castHom h (ZMod m)).toAlgebra
    (1 : ZMod m) ⊗ₜ[ZMod n] x = 0 ↔ ∃ y : N, m • y = x := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  calc
    (1 : ZMod m) ⊗ₜ[ZMod n] x = 0 ↔
        WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv h N (1 ⊗ₜ[ZMod n] x) = 0 :=
      (map_eq_zero_iff (WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv h N)
        (WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv h N).injective).symm
    _ ↔ (Submodule.Quotient.mk x : QuotSMulTop (m : ZMod n) N) = 0 := by
      rw [WeilConjectures.CurveTrace.zmodScalarTensorQuotientEquiv_one_tmul]
    _ ↔ x ∈ (m : ZMod n) • (⊤ : Submodule (ZMod n) N) := Submodule.Quotient.mk_eq_zero _
    _ ↔ ∃ y : N, m • y = x := by
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        Nat.cast_smul_eq_nsmul]

end WeilConjectures.CurveTrace

end


