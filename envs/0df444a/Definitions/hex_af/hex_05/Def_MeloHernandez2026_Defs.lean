-- Prove2me | Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
-- name    : MeloHernandez2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:02:54.69111+00:00
-- url     : https://prove2.me/theorems/af0508d5-ddbc-56b2-9dff-dcab8ee25dda
-- title:
--   Involutions, inner products, involutive inner product algebras, duals, direct sums; the group algebra involution and inner product; the trace form on matrices
-- statement:
--   For a commutative ring R and an R-algebra A: IsInvolution R s means s is additive, R-linear, reverses products and squares to the identity (Definition 1). IsInnerProduct B means the bilinear form B is symmetric and non-degenerate (Definition 3). IsIIPA s B adds the compatibility <ab, c> = <a, c b*> = <b, a* c> (Definition 4, equation (1)); IsInnerProductAlgebra B is the commutative version <ab, c> = <a, cb> = <b, ac> (Definition 5, equation (4)). perp B I is the dual {a : <a, b> = 0 for all b in I}, IsDirectSum S T means A = S (+) T, and leftMul e is the principal left ideal Ae. matInner is <S, T> = tr(T^t S) on M_n(R). For a finite group G, gStar is the classical involution sum a_g g -> sum a_g g^(-1) and gInner is <x, y> = sum_g x_g y_g on RG; hat H u = u sum_(h in H) h (u = 1/|H|); c3 a b c = a + b g + c g^2 in Z_7 C_3.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Section 2 (Definitions 1, 3, 4, 5; Examples 1 to 4), Section 3

import Mathlib

/-!
# Definitions for arXiv:2612.26599

F. D. de Melo-Hernández, C. A. Hernández-Melo, J. A. Dias de Mattos,
"On orthogonal complement ideals in involutive inner product algebras and applications
to LCD group codes" (2026).
-/

namespace MeloHernandez2026

open MonoidAlgebra

section Abstract

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Definition 1: an involution on the `R`-algebra `A`. -/
structure IsInvolution (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (s : A → A) : Prop where
  map_add : ∀ a b : A, s (a + b) = s a + s b
  map_mul : ∀ a b : A, s (a * b) = s b * s a
  map_smul : ∀ (r : R) (a : A), s (r • a) = r • s a
  invol : ∀ a : A, s (s a) = a

/-- Definition 3: an inner product on `A` is a symmetric, non-degenerate
`R`-bilinear form `A × A → R`. -/
def IsInnerProduct (B : LinearMap.BilinForm R A) : Prop :=
  (∀ x y : A, B x y = B y x) ∧ ∀ x : A, (∀ a : A, B x a = 0) → x = 0

/-- Definition 4: `(A, s, B)` is an involutive inner product algebra: `s` is an involution,
`B` is an inner product, and the compatibility relation (1)
`⟨ab, c⟩ = ⟨a, c b*⟩ = ⟨b, a* c⟩` holds. -/
def IsIIPA (s : A → A) (B : LinearMap.BilinForm R A) : Prop :=
  IsInvolution R s ∧ IsInnerProduct B ∧
    ∀ a b c : A, B (a * b) c = B a (c * s b) ∧ B (a * b) c = B b (s a * c)

/-- Definition 5: a (commutative) inner product algebra: an inner product satisfying
the compatibility relation (4) `⟨ab, c⟩ = ⟨a, cb⟩ = ⟨b, ac⟩`. -/
def IsInnerProductAlgebra (B : LinearMap.BilinForm R A) : Prop :=
  IsInnerProduct B ∧ ∀ a b c : A, B (a * b) c = B a (c * b) ∧ B (a * b) c = B b (a * c)

/-- The dual `I^⊥ = {a ∈ A | ⟨a, b⟩ = 0 for all b ∈ I}`. -/
def perp (B : LinearMap.BilinForm R A) (I : Set A) : Set A :=
  {a | ∀ b ∈ I, B a b = 0}

/-- `A = S ⊕ T` (internal direct sum of additive subsets). -/
def IsDirectSum (S T : Set A) : Prop :=
  (∀ x : A, ∃ u ∈ S, ∃ v ∈ T, x = u + v) ∧ ∀ x : A, x ∈ S → x ∈ T → x = 0

/-- The principal left ideal `A e = {a e | a ∈ A}`. -/
def leftMul (e : A) : Set A := Set.range (fun a : A => a * e)

end Abstract

section Matrix

variable (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]

/-- Example 1: the trace form `⟨S, T⟩ = tr(Tᵗ S)` on `M_n(R)`. -/
def matInner : LinearMap.BilinForm R (Matrix n n R) :=
  LinearMap.mk₂ R (fun S T => Matrix.trace (T.transpose * S))
    (fun S₁ S₂ T => by simp [Matrix.mul_add, Matrix.trace_add])
    (fun c S T => by simp [Matrix.trace_smul])
    (fun S T₁ T₂ => by simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add])
    (fun c S T => by simp [Matrix.transpose_smul, Matrix.trace_smul])

end Matrix

section GroupAlgebra

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]

/-- Example 2: the classical involution `Σ a_g g ↦ Σ a_g g⁻¹` on `RG`. -/
noncomputable def gStar (x : MonoidAlgebra R G) : MonoidAlgebra R G :=
  ofCoeff (Finsupp.equivMapDomain (Equiv.inv G) x.coeff)

variable (R G) in
/-- Example 2: the classical inner product `⟨Σ a_g g, Σ b_h h⟩ = Σ_g a_g b_g` on `RG`. -/
noncomputable def gInner : LinearMap.BilinForm R (MonoidAlgebra R G) :=
  LinearMap.mk₂ R (fun x y => ∑ g : G, x.coeff g * y.coeff g)
    (fun x₁ x₂ y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

/-- `Ĥ = |H|⁻¹ Σ_{h ∈ H} h`, for a subgroup `H` whose order is invertible in `R`
(`u` is the inverse of `|H|`). -/
noncomputable def hat (H : Subgroup G) [DecidablePred (· ∈ H)] (u : R) : MonoidAlgebra R G :=
  ∑ h ∈ Finset.univ.filter (· ∈ H), single h u

end GroupAlgebra

/-- Example 4: the generator `g` of `C_3`, written multiplicatively. -/
def gC3 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

/-- Example 4: `a + b g + c g² ∈ ℤ₇ C₃`. -/
noncomputable def c3 (a b c : ZMod 7) : MonoidAlgebra (ZMod 7) (Multiplicative (ZMod 3)) :=
  single 1 a + single gC3 b + single (gC3 * gC3) c

end MeloHernandez2026


