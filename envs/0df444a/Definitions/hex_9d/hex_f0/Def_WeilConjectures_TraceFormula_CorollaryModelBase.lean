-- Prove2me | Definitions.hex_9d.hex_f0.Def_WeilConjectures_TraceFormula_CorollaryModelBase
-- name    : WeilConjectures_TraceFormula_CorollaryModelBase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:40.257266+00:00
-- url     : https://prove2.me/theorems/9df06dfb-1f43-5304-809c-d4a9ce0eee79
-- title:
--   Lifting vectors along a surjective ring map, and the linear map from a base change attached to a semilinear map
-- statement:
--   Let $\sigma\colon R\to A$ be a homomorphism of commutative rings.
--
--   - `TraceFormula.Model.exists_comp_eq`: if $\sigma$ is surjective, every vector $v\in A^n$ is the image under $\sigma$ (coordinatewise) of some $w\in R^n$.
--   - `TraceFormula.Model.map_mulVec_comp`: for a matrix $M$ over $R$ and $w\in R^n$, $\sigma(M)\,\sigma(w)=\sigma(Mw)$, with $\sigma$ applied entrywise.
--   - `TraceFormula.Model.bcMap`: for an $R$-module $M$, an $A$-module $N$ and a $\sigma$-semilinear map $g\colon M\to N$, the $A$-linear map $A\otimes_RM\to N$, $a\otimes m\mapsto a\,g(m)$.
--
--   **Formalization Note.** $R$ and $A$ are in `Type`. In `bcMap`, $A$ is an $R$-algebra through $\sigma$. The file declares variables for complexes of modules and matrix complexes that these statements do not use. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(hσ : Function.Surjective σ)` is not a hypothesis of `map_mulVec_comp`, `bcMap`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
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
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.TraceFormula

namespace Cx

universe u v v'

variable {R : Type u} [CommRing R] {C : WeilConjectures.TraceFormula.Model.Cx.{u, v} R} {D : WeilConjectures.TraceFormula.Model.Cx.{u, v'} R}

end Cx

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

variable (hσ : Function.Surjective σ)

include hσ

lemma _root_.WeilConjectures.TraceFormula.Model.exists_comp_eq {n : ℕ} (v : Fin n → A) : ∃ w : Fin n → R, σ ∘ w = v :=
  ⟨fun b ↦ (hσ (v b)).choose, funext fun b ↦ (hσ (v b)).choose_spec⟩

variable {r r' : ℕ → ℕ} {C : WeilConjectures.TraceFormula.MatCx R r} {D : WeilConjectures.TraceFormula.MatCx R r'}

omit hσ in
lemma _root_.WeilConjectures.TraceFormula.Model.map_mulVec_comp {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (w : Fin n → R) :
    M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun j ↦ (RingHom.map_mulVec σ M w j).symm

end Tilde

section BaseChange

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)


def _root_.WeilConjectures.TraceFormula.Model.bcMap {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N]
    (g : M →ₛₗ[σ] N) : letI := σ.toAlgebra; A ⊗[R] M →ₗ[A] N :=
  letI := σ.toAlgebra
  letI : Module R N := Module.compHom N σ
  haveI : IsScalarTower R A N := ⟨fun c a x ↦ by
    change (σ c * a) • x = σ c • (a • x)
    exact mul_smul _ _ _⟩
  LinearMap.liftBaseChange A
    { toFun := g, map_add' := g.map_add, map_smul' := fun c x ↦ g.map_smulₛₗ c x }

end BaseChange

end WeilConjectures.TraceFormula.Model

end


