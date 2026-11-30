-- Prove2me | solution 1 for OAI.StableCoordinate.principal_package
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T17:57:58.042354+00:00
-- url     : https://prove2.me/submissions/17134bc2-88b1-4ff3-ada5-2927781c906f

import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_1e.hex_12.Def_StableCoordinateFour

namespace OAI
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
end OAI

universe u

section
section
namespace OAI

/-!
# The four-variable complex polynomial

Variables are zero-indexed internally: `X 0, X 1, X 2, X 3` mean the
paper's `x₁, x₂, x₃, x₄`.  The stabilization uses `Fin.castSucc`,
so its fifth independent variable is `X 4`; no subring-preservation condition
is imposed on its automorphism.

Affine fibers are encoded by their complex coordinate algebras, not by sets.
An algebra equivalence to the three-variable polynomial algebra is precisely
the algebraic affine-space conclusion.  Rectifiability is encoded by the
ambient algebra automorphism carrying the defining ideal to `(X 0)`.
-/

namespace StableCoordinate

open MvPolynomial














end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# The explicit polynomial has total degree five

The leading homogeneous part is `-2 * Q^2 * (X 1 + X 3)`, of degree five.
The remaining part has degree at most four.  Nonvanishing is checked by
ordinary evaluation, rather than assumed from a displayed expression.
-/

namespace StableCoordinate

open MvPolynomial

/-- The quadratic form in the displayed formula is homogeneous of degree two. -/
theorem Q_isHomogeneous : Q.IsHomogeneous 2 := by
  unfold Q
  exact ((isHomogeneous_X_pow (1 : Fin 4) 2).sub
    (isHomogeneous_X_pow (3 : Fin 4) 2)).add
    ((isHomogeneous_X ℂ (0 : Fin 4)).mul (isHomogeneous_X ℂ (2 : Fin 4)))

/-- Evaluate at `(x₁,x₂,x₃,x₄)=(0,1,0,0)`. -/
theorem Q_ne_zero : Q ≠ 0 := by
  intro h
  have he := congrArg (eval (fun i : Fin 4 => if i.val = 1 then (1 : ℂ) else 0)) h
  norm_num [Q] at he

/-- The source's quadratic auxiliary expression has exact degree two. -/
theorem Q_totalDegree : Q.totalDegree = 2 := Q_isHomogeneous.totalDegree Q_ne_zero

private theorem x2_add_x4_ne_zero : (X (1 : Fin 4) + X 3 : R 4) ≠ 0 := by
  intro h
  have he := congrArg (eval (fun i : Fin 4 => if i.val = 1 then (1 : ℂ) else 0)) h
  norm_num at he

/-- The exact degree-five property advertised by the principal target. -/
theorem f_totalDegree : f.totalDegree = 5 := by
  let top : R 4 := -(2 * Q ^ 2 * (X 1 + X 3))
  let low : R 4 := X 0 - 2 * Q * (X 0 * X 3)
  have htop_hom : top.IsHomogeneous 5 := by
    have hh := (((Q_isHomogeneous.pow 2).mul
      ((isHomogeneous_X ℂ (1 : Fin 4)).add (isHomogeneous_X ℂ (3 : Fin 4)))).C_mul
        (2 : ℂ)).neg
    simpa only [top, map_ofNat, mul_assoc, show 2 * 2 + 1 = 5 from rfl] using hh
  have htop_ne : top ≠ 0 := by
    dsimp [top]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Q_ne_zero))
      x2_add_x4_ne_zero)
  have htop_deg : top.totalDegree = 5 := htop_hom.totalDegree htop_ne
  have hnum : (2 : R 4).totalDegree = 0 := by
    rw [← map_ofNat (C : ℂ →+* R 4) 2, totalDegree_C]
  have hinner : (X (0 : Fin 4) * X 3 : R 4).totalDegree ≤ 2 := by
    simpa using totalDegree_mul (X (0 : Fin 4) : R 4) (X 3)
  have hmul : (2 * Q * (X 0 * X 3) : R 4).totalDegree ≤ 4 := by
    calc
      _ ≤ (2 * Q : R 4).totalDegree + (X 0 * X 3 : R 4).totalDegree := totalDegree_mul _ _
      _ ≤ ((2 : R 4).totalDegree + Q.totalDegree) + 2 :=
        Nat.add_le_add (totalDegree_mul _ _) hinner
      _ = 4 := by rw [hnum, Q_totalDegree]
  have hlow_deg : low.totalDegree ≤ 4 := by
    exact (totalDegree_sub _ _).trans (max_le (by simp) hmul)
  have hsplit : f = top + low := by
    dsimp [f, top, low]
    ring
  rw [hsplit, totalDegree_add_eq_left_of_totalDegree_lt]
  · exact htop_deg
  · omega

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Scheme-theoretic meaning of the coordinate-ring formulation

An algebra equivalence with a polynomial ring yields an isomorphism to affine
space **over the coefficient field**. The quotient presentation also supplies a
closed immersion, so neither assertion is encoded by a bare bijection of points.
-/

noncomputable section

namespace StableCoordinate
namespace AffineGeometry

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry


variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B]

/-- The natural map from the spectrum of a quotient into the ambient affine scheme. -/
def quotientEmbedding (I : Ideal A) :
    Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- This is genuinely a closed immersion. -/
instance quotientEmbedding_isClosedImmersion (I : Ideal A) :
    IsClosedImmersion (quotientEmbedding I) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

end AffineGeometry
end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# Schemes of the complex hypersurface fibers

An algebraic isomorphism of fiber coordinate rings induces an isomorphism of
affine schemes over `Spec ℂ`. Nonrectifiability excludes every ambient scheme
automorphism over the complex base, for each complex parameter.
-/

noncomputable section

namespace StableCoordinate
namespace GeometricInterpretation

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry

/-- The complex affine four-space in its standard spectrum presentation. -/
abbrev Ambient := Spec (CommRingCat.of (R 4))

/-- The fiber as a scheme, with its full coordinate-ring structure. -/
abbrev Fiber (t : ℂ) := Spec (CommRingCat.of (FiberRing t))

/-- The actual closed immersion defined by `f - t`. -/
def fiberEmbedding (t : ℂ) : Fiber t ⟶ Ambient :=
  AffineGeometry.quotientEmbedding (fiberIdeal t)

instance fiberEmbedding_isClosedImmersion (t : ℂ) :
    IsClosedImmersion (fiberEmbedding t) :=
  AffineGeometry.quotientEmbedding_isClosedImmersion (fiberIdeal t)

end GeometricInterpretation
end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# Explicit polynomial exponential shift

This file proves the exponential substitution used in Section 2 of the source,
without presupposing any locally nilpotent derivation infrastructure.  The six
variables are ordered `p, s, u, F, J, w`.  All formulas work over any commutative
ring: no characteristic-zero or field hypothesis is required for this step.
-/

namespace StableCoordinate.ExponentialShift

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev P := MvPolynomial (Fin 6) k

noncomputable def p : P k := X 0
noncomputable def s : P k := X 1
noncomputable def u : P k := X 2
noncomputable def F : P k := X 3
noncomputable def J : P k := X 4
noncomputable def w : P k := X 5

noncomputable def x : P k := s k ^ 2 - u k ^ 2 + p k * F k
noncomputable def H : P k := x k ^ 2 * F k - (1 + 2 * s k * x k) * J k -
  p k * J k ^ 2 - u k

noncomputable def t (c : k) : P k := C c * w k
noncomputable def d (c : k) : P k := 2 * u k * t k c - p k * t k c ^ 2

noncomputable def substitution (c : k) : Fin 6 → P k :=
  ![p k,
    s k + p k * x k * d k c,
    u k - p k * t k c,
    F k - (2 * s k * x k + 1) * d k c - p k * x k ^ 2 * d k c ^ 2,
    J k - x k ^ 2 * d k c,
    w k]

noncomputable def shift (c : k) : P k →ₐ[k] P k :=
  aeval (substitution k c)

@[simp] theorem shift_p (c : k) : shift k c (p k) = p k := by
  simp [shift, p, substitution]
@[simp] theorem shift_s (c : k) : shift k c (s k) = s k + p k * x k * d k c := by
  simp [shift, s, substitution]
@[simp] theorem shift_u (c : k) : shift k c (u k) = u k - p k * t k c := by
  simp [shift, u, substitution]
@[simp] theorem shift_F (c : k) : shift k c (F k) =
    F k - (2 * s k * x k + 1) * d k c - p k * x k ^ 2 * d k c ^ 2 := by
  simp [shift, F, substitution]
@[simp] theorem shift_J (c : k) : shift k c (J k) = J k - x k ^ 2 * d k c := by
  simp [shift, J, substitution]
@[simp] theorem shift_w (c : k) : shift k c (w k) = w k := by
  simp [shift, w, substitution]
@[simp] theorem shift_t (c b : k) : shift k c (t k b) = t k b := by
  simp [t, shift, w, substitution]
@[simp] theorem t_neg (c : k) : t k (-c) = -t k c := by
  simp [t]

private theorem quadratic_invariant {A : Type*} [CommRing A]
    (p s u F t : A) :
    let x := s ^ 2 - u ^ 2 + p * F
    let d := 2 * u * t - p * t ^ 2
    (s + p * x * d) ^ 2 - (u - p * t) ^ 2 +
      p * (F - (2 * s * x + 1) * d - p * x ^ 2 * d ^ 2) = x := by
  dsimp
  ring

@[simp] theorem shift_x (c : k) : shift k c (x k) = x k := by
  simp only [x, map_add, map_sub, map_pow, map_mul, shift_s, shift_u, shift_p, shift_F]
  exact quadratic_invariant (p k) (s k) (u k) (F k) (t k c)

@[simp] theorem shift_d_neg (c : k) : shift k c (d k (-c)) = -d k c := by
  simp only [d, map_sub, map_mul, map_ofNat, map_pow, shift_u, shift_t, shift_p, t_neg, map_neg]
  ring

private theorem inverse_F {A : Type*} [CommRing A] (p s F x d : A) :
    (F - (2 * s * x + 1) * d - p * x ^ 2 * d ^ 2) -
      (2 * (s + p * x * d) * x + 1) * -d - p * x ^ 2 * (-d) ^ 2 = F := by
  ring

@[simp] theorem shift_comp_neg (c : k) :
    (shift k c).comp (shift k (-c)) = AlgHom.id k (P k) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change shift k c (shift k (-c) (p k)) = p k
    simp
  · change shift k c (shift k (-c) (s k)) = s k
    simp only [shift_s, map_add, map_mul, shift_p, shift_x, shift_d_neg]
    ring
  · change shift k c (shift k (-c) (u k)) = u k
    simp only [shift_u, map_sub, map_mul, shift_p, shift_t, t_neg, map_neg]
    ring
  · change shift k c (shift k (-c) (F k)) = F k
    simp only [shift_F, map_sub, map_add, map_mul, map_ofNat, map_one, map_pow,
      shift_s, shift_x, shift_d_neg, shift_p]
    exact inverse_F (p k) (s k) (F k) (x k) (d k c)
  · change shift k c (shift k (-c) (J k)) = J k
    simp only [shift_J, map_sub, map_mul, map_pow, shift_x, shift_d_neg]
    ring
  · change shift k c (shift k (-c) (w k)) = w k
    simp

/-- The explicit exponential substitution, with inverse obtained by negating its parameter. -/
noncomputable def shiftEquiv (c : k) : P k ≃ₐ[k] P k :=
  AlgEquiv.ofAlgHom (shift k c) (shift k (-c)) (shift_comp_neg k c)
    (by simpa only [neg_neg] using shift_comp_neg k (-c))

@[simp] theorem shiftEquiv_apply (c : k) (a : P k) :
    shiftEquiv k c a = shift k c a := rfl

private theorem equation_shift {A : Type*} [CommRing A]
    (p s u F J x t d : A) :
    x ^ 2 * (F - (2 * s * x + 1) * d - p * x ^ 2 * d ^ 2) -
      (1 + 2 * (s + p * x * d) * x) * (J - x ^ 2 * d) -
      p * (J - x ^ 2 * d) ^ 2 - (u - p * t) =
      (x ^ 2 * F - (1 + 2 * s * x) * J - p * J ^ 2 - u) + p * t := by
  ring

/-- The crucial equation transport: the automorphism adds `p * c * w` to `H`. -/
theorem shift_H (c : k) : shift k c (H k) = H k + p k * t k c := by
  simp only [H, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat,
    shift_x, shift_F, shift_s, shift_J, shift_p, shift_u]
  exact equation_shift (p k) (s k) (u k) (F k) (J k) (x k) (t k c) (d k c)

end StableCoordinate.ExponentialShift

end OAI
end
end

section
section
namespace OAI

/-!
# The determinant-one linear substitution in the stabilization construction

This module formalizes the `L,N` change of variables in Section 2 of the source.
It uses six genuinely independent polynomial generators, in the order
`p,s,u,F,J,w`.  All results hold over any commutative coefficient ring.
-/

noncomputable section

namespace StableCoordinate.Linearization

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev P := MvPolynomial (Fin 6) k

/-- The part of the auxiliary quadratic not containing `p`. -/
def x0 : P k := X 1 ^ 2 - X 2 ^ 2

/-- The first new linear coordinate, denoted `L` in the manuscript. -/
def l : P k := x0 k ^ 2 * X 3 - (1 + 2 * X 1 * x0 k) * X 4

/-- The second new linear coordinate, denoted `N` in the manuscript. -/
def n : P k := (1 - 2 * X 1 * x0 k) * X 3 + 4 * X 1 ^ 2 * X 4

/-- The inverse formula for `F` in terms of the slots now called `L,N`. -/
def inverseF : P k := 4 * X 1 ^ 2 * X 3 + (1 + 2 * X 1 * x0 k) * X 4

/-- The inverse formula for `J` in terms of the slots now called `L,N`. -/
def inverseJ : P k := -(1 - 2 * X 1 * x0 k) * X 3 + x0 k ^ 2 * X 4

/-- Substitution `F ↦ L`, `J ↦ N`, fixing the other four generators. -/
def forward : P k →ₐ[k] P k :=
  aeval ![X 0, X 1, X 2, l k, n k, X 5]

/-- The inverse determinant-one substitution. -/
def backward : P k →ₐ[k] P k :=
  aeval ![X 0, X 1, X 2, inverseF k, inverseJ k, X 5]

@[simp] theorem forward_X (i : Fin 6) :
    forward k (X i) = ![X 0, X 1, X 2, l k, n k, X 5] i := by
  simp [forward]

@[simp] theorem backward_X (i : Fin 6) :
    backward k (X i) = ![X 0, X 1, X 2, inverseF k, inverseJ k, X 5] i := by
  simp [backward]

@[simp] theorem forward_x0 : forward k (x0 k) = x0 k := by
  simp [x0]

@[simp] theorem backward_x0 : backward k (x0 k) = x0 k := by
  simp [x0]

 theorem backward_comp_forward : (backward k).comp (forward k) = AlgHom.id k (P k) := by
  ext i : 1
  fin_cases i <;> simp [l, n, inverseF, inverseJ, map_ofNat] <;> ring

 theorem forward_comp_backward : (forward k).comp (backward k) = AlgHom.id k (P k) := by
  ext i : 1
  fin_cases i <;> simp [l, n, inverseF, inverseJ, map_ofNat] <;> ring

/-- The exact determinant-one `L,N` change is a polynomial algebra automorphism. -/
def equiv : P k ≃ₐ[k] P k :=
  AlgEquiv.ofAlgHom (forward k) (backward k)
    (forward_comp_backward k) (backward_comp_forward k)

@[simp] theorem equiv_apply (p : P k) : equiv k p = forward k p := rfl

@[simp] theorem equiv_symm_apply (p : P k) : (equiv k).symm p = backward k p := rfl

/-- The source's auxiliary quadratic including `p F`. -/
def x : P k := x0 k + X 0 * X 3

/-- The source hypersurface relation, extended by the independent variable `w`. -/
def h : P k := x k ^ 2 * X 3 - (1 + 2 * X 1 * x k) * X 4 - X 0 * X 4 ^ 2 - X 2

/-- The polynomial remainder `Q₀` in the source equation `H = L-u+p Q₀`. -/
def q0 : P k := 2 * x0 k * X 3 ^ 2 + X 0 * X 3 ^ 3 - 2 * X 1 * X 3 * X 4 - X 4 ^ 2

/-- The divisibility identity used to remove the nonlinear remainder. -/
theorem h_expansion : h k = l k - X 2 + X 0 * q0 k := by
  unfold h x l q0
  ring

/-- `Q₀` written in the new linear coordinates. -/
def qTrans : P k :=
  2 * x0 k * inverseF k ^ 2 + X 0 * inverseF k ^ 3 -
    2 * X 1 * inverseF k * inverseJ k - inverseJ k ^ 2

@[simp] theorem backward_q0 : backward k (q0 k) = qTrans k := by
  simp [q0, qTrans, map_ofNat]

@[simp] theorem backward_l : backward k (l k) = X 3 := by
  have hh := DFunLike.congr_fun (backward_comp_forward k) (X 3)
  simpa using hh

@[simp] theorem backward_n : backward k (n k) = X 4 := by
  have hh := DFunLike.congr_fun (backward_comp_forward k) (X 4)
  simpa using hh

/-- The source equation after the inverse `L,N` substitution. -/
theorem backward_h : backward k (h k) = X 3 - X 2 + X 0 * qTrans k := by
  rw [h_expansion]
  simp

/-- Subtract the transformed remainder from the independent new variable. -/
def minusShear : P k →ₐ[k] P k :=
  aeval ![X 0, X 1, X 2, X 3, X 4, X 5 - qTrans k]

/-- Inverse shear, adding the transformed remainder. -/
def plusShear : P k →ₐ[k] P k :=
  aeval ![X 0, X 1, X 2, X 3, X 4, X 5 + qTrans k]

@[simp] theorem minusShear_X (i : Fin 6) :
    minusShear k (X i) = ![X 0, X 1, X 2, X 3, X 4, X 5 - qTrans k] i := by
  simp [minusShear]

@[simp] theorem plusShear_X (i : Fin 6) :
    plusShear k (X i) = ![X 0, X 1, X 2, X 3, X 4, X 5 + qTrans k] i := by
  simp [plusShear]

@[simp] theorem minusShear_qTrans : minusShear k (qTrans k) = qTrans k := by
  simp [qTrans, inverseF, inverseJ, x0, map_ofNat]

@[simp] theorem plusShear_qTrans : plusShear k (qTrans k) = qTrans k := by
  simp [qTrans, inverseF, inverseJ, x0, map_ofNat]

 theorem plusShear_comp_minusShear :
    (plusShear k).comp (minusShear k) = AlgHom.id k (P k) := by
  ext i : 1
  fin_cases i <;> simp

 theorem minusShear_comp_plusShear :
    (minusShear k).comp (plusShear k) = AlgHom.id k (P k) := by
  ext i : 1
  fin_cases i <;> simp

/-- The independent-variable shear is a polynomial algebra automorphism. -/
def shearEquiv : P k ≃ₐ[k] P k :=
  AlgEquiv.ofAlgHom (minusShear k) (plusShear k)
    (minusShear_comp_plusShear k) (plusShear_comp_minusShear k)

@[simp] theorem shearEquiv_apply (p : P k) : shearEquiv k p = minusShear k p := rfl

/-- The full linearization automorphism, turning `H+p w` into an equation linear
in the slot formerly called `F`, while fixing `p`. -/
def normalization : P k ≃ₐ[k] P k :=
  (equiv k).symm.trans (shearEquiv k)

@[simp] theorem normalization_p : normalization k (X 0) = X 0 := by
  simp [normalization]

@[simp] theorem normalization_s : normalization k (X 1) = X 1 := by
  simp [normalization]

@[simp] theorem normalization_u : normalization k (X 2) = X 2 := by
  simp [normalization]

/-- The exact polynomial equation needed for the final variable elimination. -/
theorem normalization_stabilized_h :
    normalization k (h k + X 0 * X 5) = X 3 - X 2 + X 0 * X 5 := by
  change minusShear k (backward k (h k + X 0 * X 5)) = _
  simp [backward_h]
  ring

end StableCoordinate.Linearization

end

end OAI
end
end

section
section
namespace OAI

/-!
# Eliminating the last linear relation in the stabilization

The variables of the six-variable ring are ordered `p,s,u,L,N,w`.
The quotient by `L-u+p*w` is the polynomial algebra on `p,s,u,N,w`.
This file gives an actual algebra equivalence, including its effect on `p`.
-/

noncomputable section

namespace StableCoordinate.StabilizedQuotient

open MvPolynomial

abbrev P := MvPolynomial (Fin 6) ℂ
abbrev S := MvPolynomial (Fin 5) ℂ

def equation : P := X 3 - X 2 + X 0 * X 5

def equationIdeal : Ideal P := Ideal.span ({equation} : Set P)

abbrev A := P ⧸ equationIdeal

def evaluate : P →ₐ[ℂ] S :=
  aeval ![X 0, X 1, X 2, X 2 - X 0 * X 4, X 3, X 4]

@[simp] theorem evaluate_equation : evaluate equation = 0 := by
  simp [evaluate, equation]

def out : A →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ equationIdeal evaluate (by
    intro r hr
    have hi : equationIdeal ≤ RingHom.ker evaluate.toRingHom := by
      apply Ideal.span_le.mpr
      intro t ht
      rcases Set.mem_singleton_iff.mp ht with rfl
      exact evaluate_equation
    exact hi hr)

def into : S →ₐ[ℂ] A :=
  aeval ![Ideal.Quotient.mkₐ ℂ equationIdeal (X 0),
    Ideal.Quotient.mkₐ ℂ equationIdeal (X 1),
    Ideal.Quotient.mkₐ ℂ equationIdeal (X 2),
    Ideal.Quotient.mkₐ ℂ equationIdeal (X 4),
    Ideal.Quotient.mkₐ ℂ equationIdeal (X 5)]

@[simp] theorem out_mk (r : P) : out (Ideal.Quotient.mk equationIdeal r) = evaluate r := rfl

@[simp] theorem quotient_equation : Ideal.Quotient.mkₐ ℂ equationIdeal equation = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton equation))

theorem out_comp_into : out.comp into = AlgHom.id ℂ S := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [into, evaluate]

theorem into_comp_out : into.comp out = AlgHom.id ℂ A := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [evaluate, into]
  have h := quotient_equation
  simp only [equation, map_add, map_sub, map_mul] at h
  change Ideal.Quotient.mk equationIdeal (X 3) -
    Ideal.Quotient.mk equationIdeal (X 2) +
    Ideal.Quotient.mk equationIdeal (X 0) * Ideal.Quotient.mk equationIdeal (X 5) = 0 at h
  linear_combination -h

/-- The quotient by `L-u+p*w` is the five-variable polynomial algebra. -/
def equiv : A ≃ₐ[ℂ] S :=
  AlgEquiv.ofAlgHom out into out_comp_into into_comp_out

@[simp] theorem equiv_mk (r : P) : equiv (Ideal.Quotient.mk equationIdeal r) = evaluate r := rfl

@[simp] theorem equiv_p : equiv (Ideal.Quotient.mkₐ ℂ equationIdeal (X 0)) = X 0 := by
  simp [evaluate]

end StableCoordinate.StabilizedQuotient

end

end OAI
end
end

section
section
namespace OAI

/-!
# The determinant-preserving change in §2

These identities are valid in every commutative ring.  The parameter `t` gives
`(I - 2t n eᵀ) M`, and composition adds parameters.  No division by two is
needed in the coordinate formulas.
-/

namespace StableCoordinate.MatrixChange

variable {K : Type*} [CommRing K]

/-- The negative determinant of the displayed two-by-two matrix. -/
def quad (p s u F : K) : K := s ^ 2 - u ^ 2 + p * F

def pChange (t p s u F J : K) : K :=
  p + 2 * t * quad p s u F * (quad p s u F * (s - u) + p * J)

def sChange (t p s u F J : K) : K :=
  s + t * (2 * J * quad p s u F * u - p * J ^ 2 - (quad p s u F) ^ 2 * F)

def uChange (t p s u F J : K) : K :=
  u + t * (2 * s * J * quad p s u F + p * J ^ 2 - (quad p s u F) ^ 2 * F)

def FChange (t p s u F J : K) : K :=
  F + 2 * t * J * (J * (s + u) - quad p s u F * F)

/-- The defining equation of the five-variable hypersurface. -/
def relation (p s u F J : K) : K :=
  (quad p s u F) ^ 2 * F - (1 + 2 * s * quad p s u F) * J - p * J ^ 2 - u

section Maps
variable {L : Type*} [CommRing L] {G : Type*} [FunLike G K L] [RingHomClass G K L]

@[simp] lemma map_quad (h : G) (p s u F : K) :
    h (quad p s u F) = quad (h p) (h s) (h u) (h F) := by
  simp [quad]

@[simp] lemma map_pChange (h : G) (t p s u F J : K) :
    h (pChange t p s u F J) = pChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [pChange, map_ofNat]

@[simp] lemma map_sChange (h : G) (t p s u F J : K) :
    h (sChange t p s u F J) = sChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [sChange, map_ofNat]

@[simp] lemma map_uChange (h : G) (t p s u F J : K) :
    h (uChange t p s u F J) = uChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [uChange, map_ofNat]

@[simp] lemma map_FChange (h : G) (t p s u F J : K) :
    h (FChange t p s u F J) = FChange (h t) (h p) (h s) (h u) (h F) (h J) := by
  simp [FChange, map_ofNat]

@[simp] lemma map_relation (h : G) (p s u F J : K) :
    h (relation p s u F J) = relation (h p) (h s) (h u) (h F) (h J) := by
  simp [relation, map_ofNat]

end Maps

lemma quad_change (t p s u F J : K) :
    quad (pChange t p s u F J) (sChange t p s u F J)
      (uChange t p s u F J) (FChange t p s u F J) = quad p s u F := by
  unfold quad pChange sChange uChange FChange
  ring

lemma pChange_add (t r p s u F J : K) :
    pChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = pChange (t + r) p s u F J := by
  rw [pChange]
  simp only [quad_change]
  simp only [pChange, sChange, uChange]
  ring

lemma sChange_add (t r p s u F J : K) :
    sChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = sChange (t + r) p s u F J := by
  rw [sChange]
  simp only [quad_change]
  simp only [pChange, sChange, uChange, FChange]
  ring

lemma uChange_add (t r p s u F J : K) :
    uChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = uChange (t + r) p s u F J := by
  rw [uChange]
  simp only [quad_change]
  simp only [pChange, sChange, uChange, FChange]
  ring

lemma FChange_add (t r p s u F J : K) :
    FChange t (pChange r p s u F J) (sChange r p s u F J)
      (uChange r p s u F J) (FChange r p s u F J) J = FChange (t + r) p s u F J := by
  rw [FChange]
  simp only [quad_change]
  simp only [sChange, uChange, FChange]
  ring

@[simp] lemma pChange_zero (p s u F J : K) : pChange 0 p s u F J = p := by
  simp [pChange]
@[simp] lemma sChange_zero (p s u F J : K) : sChange 0 p s u F J = s := by
  simp [sChange]
@[simp] lemma uChange_zero (p s u F J : K) : uChange 0 p s u F J = u := by
  simp [uChange]
@[simp] lemma FChange_zero (p s u F J : K) : FChange 0 p s u F J = F := by
  simp [FChange]

lemma uChange_one (p s u F J : K) :
    uChange 1 p s u F J = -relation p s u F J - J := by
  unfold uChange relation
  ring

lemma relation_change_neg_one (p s u F J : K) :
    relation (pChange (-1) p s u F J) (sChange (-1) p s u F J)
      (uChange (-1) p s u F J) (FChange (-1) p s u F J) J = -J - u := by
  have h := uChange_one (pChange (-1) p s u F J) (sChange (-1) p s u F J)
      (uChange (-1) p s u F J) (FChange (-1) p s u F J) J
  rw [uChange_add] at h
  simp only [add_neg_cancel, uChange_zero] at h
  linear_combination h

end StableCoordinate.MatrixChange

end OAI
end
end

section
section
namespace OAI

/-!
# Polynomial presentation, with arbitrary additional independent variables

The source variables in `P n` are `p,s,u,F,J`, in that order, followed by
`n` independent variables.  The matrix transformation leaves those extra
variables fixed.  In particular `n=0` gives the unstabilized presentation and
`n=1` supplies the presentation needed in the one-variable stabilization.
-/

namespace StableCoordinate.Presentation

open MvPolynomial MatrixChange

noncomputable section

abbrev P (n : ℕ) := R (5 + n)

def p (n : ℕ) : P n := X ((0 : Fin 5).castAdd n)
def s (n : ℕ) : P n := X ((1 : Fin 5).castAdd n)
def u (n : ℕ) : P n := X ((2 : Fin 5).castAdd n)
def F (n : ℕ) : P n := X ((3 : Fin 5).castAdd n)
def J (n : ℕ) : P n := X ((4 : Fin 5).castAdd n)
def H (n : ℕ) : P n := relation (p n) (s n) (u n) (F n) (J n)
def relationIdeal (n : ℕ) : Ideal (P n) := Ideal.span {H n}
abbrev A (n : ℕ) := P n ⧸ relationIdeal n

def changeCoords (n : ℕ) (t : ℂ) : Fin 5 → P n :=
  ![pChange (C t) (p n) (s n) (u n) (F n) (J n),
    sChange (C t) (p n) (s n) (u n) (F n) (J n),
    uChange (C t) (p n) (s n) (u n) (F n) (J n),
    FChange (C t) (p n) (s n) (u n) (F n) (J n), J n]

def changeHom (n : ℕ) (t : ℂ) : P n →ₐ[ℂ] P n :=
  aeval (Fin.addCases (changeCoords n t) (fun i : Fin n => X (i.natAdd 5)))

@[simp] lemma changeHom_C (n : ℕ) (t c : ℂ) : changeHom n t (C c) = C c := by
  simp [changeHom]

@[simp] lemma changeHom_X_left (n : ℕ) (t : ℂ) (i : Fin 5) :
    changeHom n t (X (i.castAdd n)) = changeCoords n t i := by
  simp [changeHom]

@[simp] lemma changeHom_X_right (n : ℕ) (t : ℂ) (i : Fin n) :
    changeHom n t (X (i.natAdd 5)) = X (i.natAdd 5) := by
  simp [changeHom]

@[simp] lemma changeHom_p (n : ℕ) (t : ℂ) :
    changeHom n t (p n) = pChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [p, changeCoords]
@[simp] lemma changeHom_s (n : ℕ) (t : ℂ) :
    changeHom n t (s n) = sChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [s, changeCoords]
@[simp] lemma changeHom_u (n : ℕ) (t : ℂ) :
    changeHom n t (u n) = uChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [u, changeCoords]
@[simp] lemma changeHom_F (n : ℕ) (t : ℂ) :
    changeHom n t (F n) = FChange (C t) (p n) (s n) (u n) (F n) (J n) := by
  simp [F, changeCoords]
@[simp] lemma changeHom_J (n : ℕ) (t : ℂ) : changeHom n t (J n) = J n := by
  simp [J, changeCoords]

lemma changeHom_comp (n : ℕ) (t r : ℂ) :
    (changeHom n t).comp (changeHom n r) = changeHom n (r + t) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;>
      simp [AlgHom.comp_apply, changeCoords,
        pChange_add, sChange_add, uChange_add, FChange_add, map_add]
  · simp

lemma changeHom_zero (n : ℕ) : changeHom n 0 = AlgHom.id ℂ (P n) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [changeCoords, p, s, u, F, J]
  · simp

/-- The source's inverse matrix substitution, regarded as an algebra automorphism.
It carries the original hypersurface equation to `-J-u`. -/
def matrixEquiv (n : ℕ) : P n ≃ₐ[ℂ] P n :=
  AlgEquiv.ofAlgHom (changeHom n (-1)) (changeHom n 1)
    (by rw [changeHom_comp]; simpa using changeHom_zero n)
    (by rw [changeHom_comp]; simpa using changeHom_zero n)

@[simp] lemma matrixEquiv_apply (n : ℕ) (v : P n) :
    matrixEquiv n v = changeHom n (-1) v := rfl

@[simp] lemma matrixEquiv_symm_apply (n : ℕ) (v : P n) :
    (matrixEquiv n).symm v = changeHom n 1 v := rfl

lemma matrixEquiv_H (n : ℕ) : matrixEquiv n (H n) = -J n - u n := by
  simp [H, relation_change_neg_one]


/-- Set the transformed variable `u` equal to `-J` and retain all other variables. -/
def eliminateHom (n : ℕ) : P n →ₐ[ℂ] R (4 + n) :=
  aeval (Fin.addCases
    ![X ((0 : Fin 4).castAdd n), X ((1 : Fin 4).castAdd n),
      -X ((3 : Fin 4).castAdd n), X ((2 : Fin 4).castAdd n), X ((3 : Fin 4).castAdd n)]
    (fun i : Fin n => X (i.natAdd 4)))

/-- Include the four retained variables and all the extra variables. -/
def includeHom (n : ℕ) : R (4 + n) →ₐ[ℂ] P n :=
  aeval (Fin.addCases ![p n, s n, F n, J n] (fun i : Fin n => X (i.natAdd 5)))

@[simp] lemma eliminateHom_p (n : ℕ) : eliminateHom n (p n) = X ((0 : Fin 4).castAdd n) := by
  simp [eliminateHom, p]
@[simp] lemma eliminateHom_s (n : ℕ) : eliminateHom n (s n) = X ((1 : Fin 4).castAdd n) := by
  simp [eliminateHom, s]
@[simp] lemma eliminateHom_u (n : ℕ) : eliminateHom n (u n) = -X ((3 : Fin 4).castAdd n) := by
  simp [eliminateHom, u]
@[simp] lemma eliminateHom_F (n : ℕ) : eliminateHom n (F n) = X ((2 : Fin 4).castAdd n) := by
  simp [eliminateHom, F]
@[simp] lemma eliminateHom_J (n : ℕ) : eliminateHom n (J n) = X ((3 : Fin 4).castAdd n) := by
  simp [eliminateHom, J]

@[simp] lemma eliminateHom_X_right (n : ℕ) (i : Fin n) :
    eliminateHom n (X (i.natAdd 5)) = X (i.natAdd 4) := by
  simp [eliminateHom]
@[simp] lemma includeHom_X_right (n : ℕ) (i : Fin n) :
    includeHom n (X (i.natAdd 4)) = X (i.natAdd 5) := by
  simp [includeHom]

lemma eliminateHom_includeHom (n : ℕ) :
    (eliminateHom n).comp (includeHom n) = AlgHom.id ℂ (R (4+n)) := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [includeHom]
  · simp

/-- Quotient projection for the source hypersurface. -/
def mk (n : ℕ) : P n →ₐ[ℂ] A n := Ideal.Quotient.mkₐ ℂ (relationIdeal n)

@[simp] lemma mk_H (n : ℕ) : mk n (H n) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (by simp)

/-- Evaluation in the explicit four-variable polynomial presentation. -/
def polynomialMap (n : ℕ) : P n →ₐ[ℂ] R (4+n) :=
  (eliminateHom n).comp (matrixEquiv n).toAlgHom

@[simp] lemma polynomialMap_H (n : ℕ) : polynomialMap n (H n) = 0 := by
  change eliminateHom n (matrixEquiv n (H n)) = 0
  rw [matrixEquiv_H]
  simp

/-- The source quotient maps to the four-variable polynomial presentation. -/
def toPolynomial (n : ℕ) : A n →ₐ[ℂ] R (4+n) :=
  Ideal.Quotient.liftₐ (relationIdeal n) (polynomialMap n) (by
    apply (Ideal.span_singleton_le_iff_mem (RingHom.ker (polynomialMap n).toRingHom)).mpr
    exact polynomialMap_H n)

@[simp] lemma toPolynomial_mk (n : ℕ) (v : P n) :
    toPolynomial n (mk n v) = polynomialMap n v := rfl

/-- The inverse polynomial presentation uses the forward matrix coordinates upstairs. -/
def fromPolynomial (n : ℕ) : R (4+n) →ₐ[ℂ] A n :=
  (mk n).comp ((matrixEquiv n).symm.toAlgHom.comp (includeHom n))

lemma toPolynomial_fromPolynomial (n : ℕ) :
    (toPolynomial n).comp (fromPolynomial n) = AlgHom.id ℂ (R (4+n)) := by
  apply AlgHom.ext
  intro r
  simp only [AlgHom.comp_apply, fromPolynomial, toPolynomial_mk, polynomialMap, AlgHom.id_apply]
  change eliminateHom n ((matrixEquiv n) ((matrixEquiv n).symm (includeHom n r))) = r
  rw [AlgEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (eliminateHom_includeHom n) r

lemma mk_matrix_symm_include_eliminate (n : ℕ) :
    ((mk n).comp (matrixEquiv n).symm.toAlgHom).comp
      ((includeHom n).comp (eliminateHom n)) =
    (mk n).comp (matrixEquiv n).symm.toAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, p]
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, s]
    · change mk n ((matrixEquiv n).symm (includeHom n (eliminateHom n (u n)))) =
        mk n ((matrixEquiv n).symm (u n))
      have hj : includeHom n (X ((3 : Fin 4).castAdd n)) = J n := by simp [includeHom]
      rw [eliminateHom_u, map_neg, hj]
      simp only [map_neg, matrixEquiv_symm_apply, changeHom_J, changeHom_u, map_one]
      rw [uChange_one]
      change -(mk n (J n)) = mk n (-H n - J n)
      simp
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, F]
    · simp [AlgHom.comp_apply, eliminateHom, includeHom, J]
  · simp [AlgHom.comp_apply]

lemma fromPolynomial_toPolynomial (n : ℕ) :
    (fromPolynomial n).comp (toPolynomial n) = AlgHom.id ℂ (A n) := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply AlgHom.ext
  intro v
  change fromPolynomial n (toPolynomial n (mk n v)) = mk n v
  rw [toPolynomial_mk]
  change mk n ((matrixEquiv n).symm (includeHom n
    (eliminateHom n ((matrixEquiv n) v)))) = mk n v
  have h := DFunLike.congr_fun (mk_matrix_symm_include_eliminate n) ((matrixEquiv n) v)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using h

/-- Proposition 2.1, stable under adjoining any number of independent variables. -/
def polynomialPresentation (n : ℕ) : A n ≃ₐ[ℂ] R (4+n) :=
  AlgEquiv.ofAlgHom (toPolynomial n) (fromPolynomial n)
    (toPolynomial_fromPolynomial n) (fromPolynomial_toPolynomial n)

@[simp] lemma polynomialPresentation_mk (n : ℕ) (v : P n) :
    polynomialPresentation n (mk n v) = polynomialMap n v := rfl


/-- The distinguished source variable is exactly the polynomial in the question,
renamed into the first four variables; the extra variables are not involved. -/
lemma polynomialPresentation_p (n : ℕ) :
    polynomialPresentation n (mk n (p n)) =
      MvPolynomial.rename (Fin.castAdd n : Fin 4 → Fin (4+n)) StableCoordinate.f := by
  rw [polynomialPresentation_mk]
  simp [polynomialMap, pChange, quad, StableCoordinate.f, StableCoordinate.Q, map_ofNat]
  ring

@[simp] lemma polynomialPresentation_extra (n : ℕ) (i : Fin n) :
    polynomialPresentation n (mk n (X (i.natAdd 5))) = X (i.natAdd 4) := by
  simp [polynomialMap]

/-- The unstabilized polynomial presentation. -/
abbrev originalPresentation : A 0 ≃ₐ[ℂ] R 4 := polynomialPresentation 0

lemma originalPresentation_p : originalPresentation (mk 0 (p 0)) = StableCoordinate.f := by
  simpa using polynomialPresentation_p 0

/-- The same presentation after adjoining one independent variable. -/
abbrev stabilizedPresentation : A 1 ≃ₐ[ℂ] R 5 := polynomialPresentation 1

lemma stabilizedPresentation_p :
    stabilizedPresentation (mk 1 (p 1)) = stabilize StableCoordinate.f := by
  have hi : (Fin.castAdd 1 : Fin 4 → Fin 5) = Fin.castSucc := by
    funext i
    apply Fin.ext
    rfl
  simpa [stabilize, hi] using polynomialPresentation_p 1

end
end StableCoordinate.Presentation

end OAI
end
end

section
section
namespace OAI

/-!
# Stabilization assembly

The exponential shift is transported through the principal hypersurface ideal.
The final assembly will combine this with the polynomial presentation and the
linear elimination isomorphisms. No statement here assumes the principal target.
-/
namespace StableCoordinate
namespace Stabilization

open MvPolynomial

noncomputable def presentationIdeal : Ideal (R 6) :=
  Ideal.span ({ExponentialShift.H ℂ} : Set (R 6))

noncomputable def shiftedIdeal : Ideal (R 6) :=
  Ideal.span ({ExponentialShift.H ℂ + ExponentialShift.p ℂ * ExponentialShift.w ℂ} : Set (R 6))

abbrev PresentationRing := R 6 ⧸ presentationIdeal
abbrev ShiftedRing := R 6 ⧸ shiftedIdeal

/-- The explicit exponential substitution identifies the two hypersurface rings. -/
noncomputable def shiftQuotientEquiv : PresentationRing ≃ₐ[ℂ] ShiftedRing :=
  Ideal.quotientEquivAlg presentationIdeal shiftedIdeal
    (ExponentialShift.shiftEquiv ℂ 1) (by
      have h : ExponentialShift.shiftEquiv ℂ 1 (ExponentialShift.H ℂ) =
          ExponentialShift.H ℂ + ExponentialShift.p ℂ * ExponentialShift.w ℂ := by
        rw [ExponentialShift.shiftEquiv_apply, ExponentialShift.shift_H]
        congr 1
        simp only [ExponentialShift.t, map_one, one_mul]
      rw [presentationIdeal, shiftedIdeal, Ideal.map_span, Set.image_singleton]
      exact congrArg (fun a : R 6 => Ideal.span ({a} : Set (R 6))) h.symm)

@[simp] theorem shiftQuotientEquiv_mk (a : R 6) :
    shiftQuotientEquiv (Ideal.Quotient.mk presentationIdeal a) =
      Ideal.Quotient.mk shiftedIdeal (ExponentialShift.shiftEquiv ℂ 1 a) := rfl

@[simp] theorem shiftQuotientEquiv_p :
    shiftQuotientEquiv (Ideal.Quotient.mk presentationIdeal (X 0)) =
      Ideal.Quotient.mk shiftedIdeal (X 0) := by
  change Ideal.Quotient.mk shiftedIdeal
    (ExponentialShift.shiftEquiv ℂ 1 (ExponentialShift.p ℂ)) = _
  rw [ExponentialShift.shiftEquiv_apply, ExponentialShift.shift_p]
  rfl

/-- Normalize the shifted equation to the monic linear equation `F-u+p*w`. -/
noncomputable def normalizationQuotientEquiv : ShiftedRing ≃ₐ[ℂ] StabilizedQuotient.A :=
  Ideal.quotientEquivAlg shiftedIdeal StabilizedQuotient.equationIdeal
    (Linearization.normalization ℂ) (by
      have h : Linearization.normalization ℂ
          (ExponentialShift.H ℂ + ExponentialShift.p ℂ * ExponentialShift.w ℂ) =
          StabilizedQuotient.equation := by
        exact Linearization.normalization_stabilized_h ℂ
      rw [shiftedIdeal, StabilizedQuotient.equationIdeal, Ideal.map_span, Set.image_singleton]
      exact congrArg (fun a : R 6 => Ideal.span ({a} : Set (R 6))) h.symm)

@[simp] theorem normalizationQuotientEquiv_mk (a : R 6) :
    normalizationQuotientEquiv (Ideal.Quotient.mk shiftedIdeal a) =
      Ideal.Quotient.mk StabilizedQuotient.equationIdeal (Linearization.normalization ℂ a) := rfl

/-- The shifted hypersurface is a five-variable polynomial ring, with `p` as
its first coordinate. This is the explicit final variable elimination. -/
noncomputable def eliminateQuotientEquiv : ShiftedRing ≃ₐ[ℂ] R 5 :=
  normalizationQuotientEquiv.trans StabilizedQuotient.equiv

@[simp] theorem eliminateQuotientEquiv_p :
    eliminateQuotientEquiv (Ideal.Quotient.mk shiftedIdeal (X 0)) = X 0 := by
  simp [eliminateQuotientEquiv, StabilizedQuotient.evaluate]

/-- The original presented hypersurface, after adjoining `w`, is a polynomial
ring in which the distinguished `p` is the first coordinate. -/
noncomputable def stablePresentationEquiv : PresentationRing ≃ₐ[ℂ] R 5 :=
  shiftQuotientEquiv.trans eliminateQuotientEquiv

private theorem trans_apply_eq {K A B C : Type*} [CommSemiring K]
    [CommSemiring A] [CommSemiring B] [CommSemiring C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (e : A ≃ₐ[K] B) (d : B ≃ₐ[K] C) (a : A) (b : B) (c : C)
    (he : e a = b) (hd : d b = c) : e.trans d a = c := by
  rw [AlgEquiv.trans_apply, he, hd]

@[simp] theorem stablePresentationEquiv_p :
    stablePresentationEquiv (Ideal.Quotient.mk presentationIdeal (X 0)) = X 0 :=
  trans_apply_eq shiftQuotientEquiv eliminateQuotientEquiv _ _ _
    shiftQuotientEquiv_p eliminateQuotientEquiv_p

/-- Composition interface: two polynomial presentations of the same algebra,
with the specified images of one element, produce the required automorphism.
This is only a supporting theorem; its hypotheses must be discharged by the
explicit presentation and elimination constructions. -/
theorem oneStable_of_presentations {A : Type*} [CommRing A] [Algebra ℂ A]
    (p : A) (present eliminate : A ≃ₐ[ℂ] R 5)
    (hpresent : present p = stabilize f) (heliminate : eliminate p = X 0) :
    IsOneStableCoordinate f := by
  refine ⟨present.symm.trans eliminate, ?_⟩
  rw [AlgEquiv.trans_apply, ← hpresent, AlgEquiv.symm_apply_apply, heliminate]

end Stabilization

/-- The exact degree-five polynomial of the paper is a coordinate after
adjoining one independent variable. The witnessing automorphism is built from
explicit matrix, exponential, and linear/shear polynomial substitutions. -/
theorem f_isOneStableCoordinate : IsOneStableCoordinate f := by
  exact Stabilization.oneStable_of_presentations
    (Presentation.mk 1 (Presentation.p 1))
    Presentation.stabilizedPresentation
    Stabilization.stablePresentationEquiv
    Presentation.stabilizedPresentation_p
    Stabilization.stablePresentationEquiv_p

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# The added variable is a genuine polynomial indeterminate

The target encodes `R[w]` as a polynomial algebra on five independent
variables. Here that encoding is identified with the literal univariate
polynomial ring over `R 4`, fixing all original variables. Conjugating
algebra automorphisms through this equivalence shows that the target's
stabilization criterion is exactly the one in the source, with no
condition that the automorphism preserve the coefficient subring.
-/

namespace StableCoordinate

open MvPolynomial

/-- The last of five independent variables becomes the new indeterminate;
the first four become coefficient variables. -/
noncomputable def stabilizationEquiv : R 5 ≃ₐ[ℂ] Polynomial (R 4) :=
  (renameEquiv ℂ (finSuccEquivLast : Fin 5 ≃ Option (Fin 4))).trans
    (optionEquivLeft ℂ (Fin 4))

@[simp]
theorem stabilizationEquiv_X_castSucc (i : Fin 4) :
    stabilizationEquiv (X i.castSucc) = Polynomial.C (X i) := by
  simp [stabilizationEquiv, renameEquiv_apply]

@[simp]
theorem stabilizationEquiv_X_last :
    stabilizationEquiv (X 4) = Polynomial.X := by
  have h : (finSuccEquivLast : Fin 5 ≃ Option (Fin 4)) (4 : Fin 5) = none :=
    finSuccEquivLast_last
  simp [stabilizationEquiv, renameEquiv_apply, h]

@[simp]
theorem stabilizationEquiv_stabilize (g : R 4) :
    stabilizationEquiv (stabilize g) = Polynomial.C g := by
  have h : stabilizationEquiv.toAlgHom.comp stabilize =
      (Polynomial.CAlgHom : R 4 →ₐ[ℂ] Polynomial (R 4)) := by
    ext i
    simp [stabilize]
  exact AlgHom.congr_fun h g

@[simp]
theorem stabilizationEquiv_symm_C (g : R 4) :
    stabilizationEquiv.symm (Polynomial.C g) = stabilize g := by
  apply stabilizationEquiv.injective
  simp

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Nonzero fibers of the polynomial hypersurface presentation

Source: `sources/build/source/sections/02-construction.tex`, especially
`con:quadric-identity`, `con:localized-inverse`, and `prop:fibers`.

The variables of `P5 K` are ordered `p,s,u,F,J`. This file proves the
explicit algebra equivalence

`K[p,s,u,F,J] / (H, p-l) ≃ₐ[K] K[x,y,z]` for every nonzero `l : K`.

It uses actual quotient algebras and mutually inverse algebra homomorphisms,
not a pointwise bijection. The identities work over any commutative ring
with an inverse to `p`; the quotient construction is stated over any field.
The transport from the presentation to the exact four-variable polynomial
is supplied separately by the polynomial-presentation equivalence.
-/

noncomputable section

namespace StableCoordinate.NonzeroFiber

variable {K : Type*} [CommRing K]

def quadric (p s u F : K) : K := s^2 - u^2 + p*F

def relation (p s u F J : K) : K :=
  (quadric p s u F)^2 * F - (1+2*s*quadric p s u F)*J - p*J^2-u

def xCoord (p s u F : K) : K := quadric p s u F

def yCoord (p s u F : K) : K := s + quadric p s u F * (quadric p s u F + u^2)

def zCoord (p s u F J : K) : K := s * quadric p s u F + p*J

theorem quadric_identity (p s u F J : K) :
    xCoord p s u F * yCoord p s u F - zCoord p s u F J * (zCoord p s u F J + 1) =
      p * (relation p s u F J + u) := by
  unfold xCoord yCoord zCoord relation quadric
  ring

end StableCoordinate.NonzeroFiber

namespace StableCoordinate.NonzeroFiber

variable {K : Type*} [CommRing K]

def inverseU (t x y z : K) : K := t * (x*y - z*(z+1))
def inverseS (t x y z : K) : K := y-x*(x+(inverseU t x y z)^2)
def inverseF (t x y z : K) : K := t*(x-(inverseS t x y z)^2+(inverseU t x y z)^2)
def inverseJ (t x y z : K) : K := t*(z-inverseS t x y z*x)

theorem x_inverse (p t x y z : K) (hpt : p*t=1) :
    xCoord p (inverseS t x y z) (inverseU t x y z) (inverseF t x y z) = x := by
  unfold xCoord quadric inverseF
  rw [← mul_assoc, hpt, one_mul]
  ring

theorem y_inverse (p t x y z : K) (hpt : p*t=1) :
    yCoord p (inverseS t x y z) (inverseU t x y z) (inverseF t x y z) = y := by
  change inverseS t x y z + xCoord p (inverseS t x y z) (inverseU t x y z)
    (inverseF t x y z) * (xCoord p (inverseS t x y z) (inverseU t x y z)
    (inverseF t x y z) + inverseU t x y z ^ 2) = y
  rw [x_inverse p t x y z hpt]
  unfold inverseS
  ring

theorem z_inverse (p t x y z : K) (hpt : p*t=1) :
    zCoord p (inverseS t x y z) (inverseU t x y z) (inverseF t x y z)
      (inverseJ t x y z) = z := by
  change inverseS t x y z * xCoord p (inverseS t x y z) (inverseU t x y z)
    (inverseF t x y z) + p*inverseJ t x y z = z
  rw [x_inverse p t x y z hpt]
  unfold inverseJ
  rw [← mul_assoc, hpt, one_mul]
  ring

theorem inverseU_forward (p t s u F J : K) (hpt : p*t=1)
    (hH : relation p s u F J = 0) :
    inverseU t (xCoord p s u F) (yCoord p s u F) (zCoord p s u F J) = u := by
  unfold inverseU
  rw [quadric_identity, hH, zero_add, ← mul_assoc, mul_comm t p, hpt, one_mul]

theorem inverseS_forward (p t s u F J : K) (hpt : p*t=1)
    (hH : relation p s u F J = 0) :
    inverseS t (xCoord p s u F) (yCoord p s u F) (zCoord p s u F J) = s := by
  unfold inverseS
  rw [inverseU_forward p t s u F J hpt hH]
  unfold xCoord yCoord
  ring

theorem inverseF_forward (p t s u F J : K) (hpt : p*t=1)
    (hH : relation p s u F J = 0) :
    inverseF t (xCoord p s u F) (yCoord p s u F) (zCoord p s u F J) = F := by
  unfold inverseF
  rw [inverseU_forward p t s u F J hpt hH, inverseS_forward p t s u F J hpt hH]
  unfold xCoord quadric
  have ht : t*p=1 := by simpa [mul_comm] using hpt
  calc
    t * (s ^ 2 - u ^ 2 + p * F - s ^ 2 + u ^ 2) = (t*p)*F := by ring
    _ = F := by rw [ht, one_mul]

theorem inverseJ_forward (p t s u F J : K) (hpt : p*t=1)
    (hH : relation p s u F J = 0) :
    inverseJ t (xCoord p s u F) (yCoord p s u F) (zCoord p s u F J) = J := by
  unfold inverseJ
  rw [inverseS_forward p t s u F J hpt hH]
  unfold zCoord xCoord
  have ht : t*p=1 := by simpa [mul_comm] using hpt
  calc
    t * (s * quadric p s u F + p * J - s * quadric p s u F) = (t*p)*J := by ring
    _ = J := by rw [ht, one_mul]

end StableCoordinate.NonzeroFiber

namespace StableCoordinate.NonzeroFiber

variable {K : Type*} [CommRing K]

theorem relation_inverse (p t x y z : K) (hpt : p*t=1) :
    relation p (inverseS t x y z) (inverseU t x y z) (inverseF t x y z)
      (inverseJ t x y z) = 0 := by
  have hq := quadric_identity p (inverseS t x y z) (inverseU t x y z)
    (inverseF t x y z) (inverseJ t x y z)
  rw [x_inverse p t x y z hpt, y_inverse p t x y z hpt,
    z_inverse p t x y z hpt] at hq
  have hu : p*inverseU t x y z = x*y-z*(z+1) := by
    unfold inverseU
    rw [← mul_assoc, hpt, one_mul]
  have hz : p*relation p (inverseS t x y z) (inverseU t x y z)
      (inverseF t x y z) (inverseJ t x y z) = 0 := by
    calc
      _ = p*(relation p (inverseS t x y z) (inverseU t x y z)
        (inverseF t x y z) (inverseJ t x y z) + inverseU t x y z) -
        p*inverseU t x y z := by ring
      _ = 0 := by rw [← hq, hu, sub_self]
  calc
    _ = t*(p*relation p (inverseS t x y z) (inverseU t x y z)
      (inverseF t x y z) (inverseJ t x y z)) := by
        rw [← mul_assoc, mul_comm t p, hpt, one_mul]
    _ = 0 := by rw [hz, mul_zero]

end StableCoordinate.NonzeroFiber

namespace StableCoordinate.NonzeroFiber

open MvPolynomial

section Quotient
variable {K : Type*} [Field K]

abbrev P5 (K : Type*) [CommRing K] := MvPolynomial (Fin 5) K
abbrev P3 (K : Type*) [CommRing K] := MvPolynomial (Fin 3) K

def H : P5 K := relation (X 0) (X 1) (X 2) (X 3) (X 4)

def fiberIdeal (l : K) : Ideal (P5 K) := Ideal.span {H, X 0-C l}

abbrev Fiber (l : K) := P5 K ⧸ fiberIdeal l

def mk (l : K) : P5 K →ₐ[K] Fiber l := Ideal.Quotient.mkₐ K (fiberIdeal l)

def decode (l : K) : Fin 5 → P3 K :=
  ![C l,
    inverseS (C l⁻¹) (X 0) (X 1) (X 2),
    inverseU (C l⁻¹) (X 0) (X 1) (X 2),
    inverseF (C l⁻¹) (X 0) (X 1) (X 2),
    inverseJ (C l⁻¹) (X 0) (X 1) (X 2)]

def forward (l : K) : P5 K →ₐ[K] P3 K := MvPolynomial.aeval (decode l)

@[simp] theorem forward_X (l : K) (i : Fin 5) : forward l (X i) = decode l i :=
  MvPolynomial.aeval_X _ _

@[simp] theorem forward_C (l c : K) : forward l (C c) = C c :=
  MvPolynomial.aeval_C _ _

theorem constants_inv (l : K) (hl : l≠0) :
    (C l : P3 K)*C l⁻¹=1 := by rw [← map_mul, mul_inv_cancel₀ hl, map_one]

theorem forward_H (l : K) (hl : l≠0) : forward l H = 0 := by
  unfold H
  simp only [relation, quadric, map_sub, map_add, map_mul, map_pow, map_one,
    map_ofNat, forward_X]
  change relation (C l) (inverseS (C l⁻¹) (X 0) (X 1) (X 2))
    (inverseU (C l⁻¹) (X 0) (X 1) (X 2))
    (inverseF (C l⁻¹) (X 0) (X 1) (X 2))
    (inverseJ (C l⁻¹) (X 0) (X 1) (X 2)) = 0
  exact relation_inverse (C l : P3 K) (C l⁻¹) (X 0) (X 1) (X 2) (constants_inv l hl)

theorem forward_relation (l : K) : forward l (X 0-C l) = 0 := by
  simp [decode]

theorem forward_kills (l : K) (hl : l≠0) : ∀ a ∈ fiberIdeal l, forward l a=0 := by
  intro a ha
  rcases Ideal.mem_span_pair.mp ha with ⟨b,c,rfl⟩
  simp [forward_H l hl, forward_relation l]

def toPoly (l : K) (hl : l≠0) : Fiber l →ₐ[K] P3 K :=
  Ideal.Quotient.liftₐ (fiberIdeal l) (forward l) (forward_kills l hl)

@[simp] theorem toPoly_mk (l : K) (hl : l≠0) (a : P5 K) :
    toPoly l hl (mk l a)=forward l a := by
  rfl

def encode (l : K) : Fin 3 → Fiber l :=
  ![xCoord (mk l (X 0)) (mk l (X 1)) (mk l (X 2)) (mk l (X 3)),
    yCoord (mk l (X 0)) (mk l (X 1)) (mk l (X 2)) (mk l (X 3)),
    zCoord (mk l (X 0)) (mk l (X 1)) (mk l (X 2)) (mk l (X 3)) (mk l (X 4))]

def fromPoly (l : K) : P3 K →ₐ[K] Fiber l := MvPolynomial.aeval (encode l)

@[simp] theorem fromPoly_X (l : K) (i : Fin 3) : fromPoly l (X i)=encode l i :=
  MvPolynomial.aeval_X _ _

@[simp] theorem fromPoly_C (l c : K) : fromPoly l (C c)=algebraMap K (Fiber l) c :=
  MvPolynomial.aeval_C _ _

end Quotient
end StableCoordinate.NonzeroFiber

namespace StableCoordinate.NonzeroFiber

open MvPolynomial
variable {K : Type*} [Field K]

theorem mk_H (l : K) : mk l H = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (by simp)

theorem mk_p (l : K) : mk l (X 0) = algebraMap K (Fiber l) l := by
  have hr : mk l (X 0-C l) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  simpa only [map_sub, AlgHom.commutes, algebraMap_eq] using sub_eq_zero.mp hr

theorem mk_relation (l : K) :
    relation (mk l (X 0)) (mk l (X 1)) (mk l (X 2)) (mk l (X 3)) (mk l (X 4))=0 := by
  simpa only [H, relation, quadric, map_sub, map_add, map_mul, map_pow, map_one,
    map_ofNat] using mk_H l

theorem mk_unit (l : K) (hl : l≠0) :
    mk l (X 0)*algebraMap K (Fiber l) l⁻¹=1 := by
  rw [mk_p, ← map_mul, mul_inv_cancel₀ hl, map_one]

theorem toPoly_fromPoly (l : K) (hl : l≠0) :
    (toPoly l hl).comp (fromPoly l) = AlgHom.id K (P3 K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simpa [encode, xCoord, quadric, decode] using
      (x_inverse (C l : P3 K) (C l⁻¹) (X 0) (X 1) (X 2) (constants_inv l hl))
  · simpa [encode, xCoord, yCoord, quadric, decode] using
      (y_inverse (C l : P3 K) (C l⁻¹) (X 0) (X 1) (X 2) (constants_inv l hl))
  · simpa [encode, xCoord, zCoord, quadric, decode] using
      (z_inverse (C l : P3 K) (C l⁻¹) (X 0) (X 1) (X 2) (constants_inv l hl))

end StableCoordinate.NonzeroFiber

namespace StableCoordinate.NonzeroFiber

open MvPolynomial
variable {K : Type*} [Field K]

theorem fromPoly_toPoly (l : K) (hl : l≠0) :
    (fromPoly l).comp (toPoly l hl) = AlgHom.id K (Fiber l) := by
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  intro i
  change fromPoly l (toPoly l hl (mk l (X i))) = mk l (X i)
  rw [toPoly_mk, forward_X]
  fin_cases i
  · simpa [decode] using (mk_p l).symm
  · simpa [decode, encode, inverseS, inverseU] using
      (inverseS_forward (mk l (X 0)) (algebraMap K (Fiber l) l⁻¹)
        (mk l (X 1)) (mk l (X 2)) (mk l (X 3)) (mk l (X 4))
        (mk_unit l hl) (mk_relation l))
  · simpa [decode, encode, inverseU] using
      (inverseU_forward (mk l (X 0)) (algebraMap K (Fiber l) l⁻¹)
        (mk l (X 1)) (mk l (X 2)) (mk l (X 3)) (mk l (X 4))
        (mk_unit l hl) (mk_relation l))
  · simpa [decode, encode, inverseF, inverseS, inverseU] using
      (inverseF_forward (mk l (X 0)) (algebraMap K (Fiber l) l⁻¹)
        (mk l (X 1)) (mk l (X 2)) (mk l (X 3)) (mk l (X 4))
        (mk_unit l hl) (mk_relation l))
  · simpa [decode, encode, inverseJ, inverseS, inverseU] using
      (inverseJ_forward (mk l (X 0)) (algebraMap K (Fiber l) l⁻¹)
        (mk l (X 1)) (mk l (X 2)) (mk l (X 3)) (mk l (X 4))
        (mk_unit l hl) (mk_relation l))

/-- The explicit algebraic nonzero-fiber calculation, valid over any field. -/
def nonzeroFiberEquiv (l : K) (hl : l≠0) : Fiber l ≃ₐ[K] P3 K :=
  AlgEquiv.ofAlgHom (toPoly l hl) (fromPoly l) (toPoly_fromPoly l hl) (fromPoly_toPoly l hl)

end StableCoordinate.NonzeroFiber

end

end OAI
end
end

section
section
namespace OAI

/-!
# Successive hypersurface and fiber quotients

The source uses `A = P/(H)` and then `A/(p-lam)`.  This file identifies the
successive quotient, as an algebra, with `P/(H,p-lam)`.  It is purely a
quotient interface and contains no geometric or polynomial hypotheses.
-/

namespace StableCoordinate
namespace IteratedQuotient

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The ideal generated by a single equation. -/
abbrev relationIdeal (a : A) : Ideal A := Ideal.span {a}

/-- The ideal generated by two simultaneous equations. -/
abbrev pairIdeal (a b : A) : Ideal A := Ideal.span {a, b}

lemma span_pair_eq_sup (a b : A) :
    pairIdeal A a b = relationIdeal A a ⊔ relationIdeal A b := by
  rw [pairIdeal, relationIdeal, relationIdeal, Ideal.span_insert]

lemma map_relationIdeal (a b : A) :
    (relationIdeal A b).map (Ideal.Quotient.mkₐ k (relationIdeal A a)) =
      Ideal.span {Ideal.Quotient.mk (relationIdeal A a) b} := by
  simp only [relationIdeal, Ideal.map_span, Set.image_singleton,
    Ideal.Quotient.mkₐ_eq_mk]

/-- Two successive principal quotients are the quotient by the pair of equations. -/
noncomputable def equiv (a b : A) :
    ((A ⧸ relationIdeal A a) ⧸
      Ideal.span {Ideal.Quotient.mk (relationIdeal A a) b}) ≃ₐ[k]
        A ⧸ pairIdeal A a b :=
  (Ideal.quotientEquivAlgOfEq k (map_relationIdeal k A a b).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ k (relationIdeal A a)
      (relationIdeal A b)).trans
        (Ideal.quotientEquivAlgOfEq k (span_pair_eq_sup A a b).symm))

@[simp] theorem equiv_mk_mk (a b x : A) :
    equiv k A a b
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk (relationIdeal A a) x)) =
        Ideal.Quotient.mk (pairIdeal A a b) x := by
  rfl

@[simp] theorem equiv_symm_mk (a b x : A) :
    (equiv k A a b).symm (Ideal.Quotient.mk (pairIdeal A a b) x) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (relationIdeal A a) x) := by
  apply (equiv k A a b).injective
  simp

/-- Ring-theoretic fibers have the expected simultaneous-equation presentation,
with the scalar subtraction performed in the appropriate algebra at each stage. -/
noncomputable def fiberEquiv (H p : A) (lam : k) :
    ((A ⧸ relationIdeal A H) ⧸ Ideal.span {
      Ideal.Quotient.mk (relationIdeal A H) p -
        algebraMap k (A ⧸ relationIdeal A H) lam}) ≃ₐ[k]
      A ⧸ pairIdeal A H (p - algebraMap k A lam) :=
  (Ideal.quotientEquivAlgOfEq k (by
    congr 1)).trans
      (equiv k A H (p - algebraMap k A lam))

@[simp] theorem fiberEquiv_mk_mk (H p x : A) (lam : k) :
    fiberEquiv k A H p lam
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk (relationIdeal A H) x)) =
        Ideal.Quotient.mk (pairIdeal A H (p - algebraMap k A lam)) x := by
  rfl

@[simp] theorem fiberEquiv_symm_mk (H p x : A) (lam : k) :
    (fiberEquiv k A H p lam).symm
      (Ideal.Quotient.mk (pairIdeal A H (p - algebraMap k A lam)) x) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk (relationIdeal A H) x) := by
  apply (fiberEquiv k A H p lam).injective
  simp

end IteratedQuotient
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Transporting hypersurface coordinate rings

The polynomial-presentation, stabilization, and fiber arguments use algebra
equivalences of ambient rings.  This file records the induced equivalences of
principal quotients, including their action on representatives.  In particular,
transporting a distinguished element transports *all* of its fibers, without
excluding the zero fiber.
-/

noncomputable section

namespace StableCoordinate

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-- An ambient algebra equivalence carrying one equation to another induces an
algebra equivalence of their hypersurface coordinate rings. -/
def principalQuotientEquiv (e : A ≃ₐ[k] B) (p : A) (q : B) (hpq : e p = q) :
    (A ⧸ Ideal.span {p}) ≃ₐ[k] (B ⧸ Ideal.span {q}) :=
  Ideal.quotientEquivAlg _ _ e (by
    simp only [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun b : B => Ideal.span {b}) hpq.symm)

@[simp]
theorem principalQuotientEquiv_mk (e : A ≃ₐ[k] B) (p : A) (q : B)
    (hpq : e p = q) (a : A) :
    principalQuotientEquiv e p q hpq (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (e a) := rfl

@[simp]
theorem principalQuotientEquiv_symm_mk (e : A ≃ₐ[k] B) (p : A) (q : B)
    (hpq : e p = q) (b : B) :
    (principalQuotientEquiv e p q hpq).symm (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (e.symm b) := rfl

/-- The equivalence induced on the fiber over an arbitrary scalar `c`.  No
nonzero hypothesis is needed: this is equally valid for the zero fiber. -/
def fiberQuotientEquiv (e : A ≃ₐ[k] B) (p : A) (q : B)
    (hpq : e p = q) (c : k) :
    (A ⧸ Ideal.span {p - algebraMap k A c}) ≃ₐ[k]
      (B ⧸ Ideal.span {q - algebraMap k B c}) :=
  principalQuotientEquiv e _ _ (by simp only [map_sub, hpq, e.commutes])

@[simp]
theorem fiberQuotientEquiv_mk (e : A ≃ₐ[k] B) (p : A) (q : B)
    (hpq : e p = q) (c : k) (a : A) :
    fiberQuotientEquiv e p q hpq c (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (e a) := rfl

@[simp]
theorem fiberQuotientEquiv_symm_mk (e : A ≃ₐ[k] B) (p : A) (q : B)
    (hpq : e p = q) (c : k) (b : B) :
    (fiberQuotientEquiv e p q hpq c).symm (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (e.symm b) := rfl

end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# Transport of the proved nonzero-fiber calculation

This module connects the simultaneous-equation calculation in `NonzeroFiber`
to the manuscript's successive quotient `A/(p-l)`, then transports it through
any proved polynomial-presentation equivalence. The eventual exact-polynomial
endpoint supplies the presentation equivalence; these generic transport lemmas
are not substituted for that endpoint.
-/

noncomputable section

namespace StableCoordinate.NonzeroFiber

open MvPolynomial

variable {K : Type*} [Field K]

/-- The manuscript's five-generator single-relation presentation. -/
abbrev Source (K : Type*) [Field K] := P5 K ⧸ Ideal.span {(H : P5 K)}

/-- The distinguished element `p` in the manuscript presentation. -/
def sourceP : Source K := Ideal.Quotient.mk _ (X 0)

/-- Every nonzero fiber of the manuscript presentation is a polynomial algebra. -/
def sourceFiberEquiv (l : K) (hl : l≠0) :
    (Source K ⧸ Ideal.span {sourceP - algebraMap K (Source K) l}) ≃ₐ[K] P3 K :=
  (IteratedQuotient.fiberEquiv K (P5 K) H (X 0) l).trans (nonzeroFiberEquiv l hl)

/-- Transfer the proved nonzero-fiber equivalence through a separately proved
presentation equivalence that carries `p` to a specified polynomial. -/
def transportedFiberEquiv {B : Type*} [CommRing B] [Algebra K B]
    (e : Source K ≃ₐ[K] B) (g : B) (hg : e sourceP=g) (l : K) (hl : l≠0) :
    (B ⧸ Ideal.span {g-algebraMap K B l}) ≃ₐ[K] P3 K :=
  (fiberQuotientEquiv e sourceP g hg l).symm.trans (sourceFiberEquiv l hl)

end StableCoordinate.NonzeroFiber

end

end OAI
end
end

section
section
namespace OAI

/-!
# Nonzero fibers of the four-variable polynomial

The matrix presentation identifies its distinguished element with exactly
`StableCoordinate.f`.  Composing that presentation with the nonzero-fiber calculation gives an
affine coordinate-algebra isomorphism for every nonzero complex parameter.
-/

noncomputable section

namespace StableCoordinate

/-- Every nonzero complex fiber of the exact polynomial has affine-three-space
coordinate algebra. The zero fiber is treated in `ZeroFiberExact`. -/
def exactNonzeroFiberEquiv (l : ℂ) (hl : l≠0) : FiberRing l ≃ₐ[ℂ] R 3 :=
  NonzeroFiber.transportedFiberEquiv Presentation.originalPresentation f
    Presentation.originalPresentation_p l hl

theorem isAffineThreeSpaceFiber_of_ne_zero (l : ℂ) (hl : l≠0) :
    IsAffineThreeSpaceFiber l :=
  ⟨exactNonzeroFiberEquiv l hl⟩

end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# The zero-fiber elimination

The quotient by the specialized defining equation of Section 2 is a polynomial
algebra in three independent variables.  The construction is an algebra
isomorphism, not merely a bijection on points, and works over any commutative
coefficient ring.
-/

noncomputable section

namespace StableCoordinate.ZeroFiber

open MvPolynomial

variable (K : Type*) [CommRing K]

abbrev Four := MvPolynomial (Fin 4) K
abbrev Three := MvPolynomial (Fin 3) K

def squareDifference : Four K := X 0 ^ 2 - X 1 ^ 2

def relation : Four K :=
  squareDifference K ^ 2 * X 2 - (1 + 2 * X 0 * squareDifference K) * X 3 - X 1

def relationIdeal : Ideal (Four K) := Ideal.span {relation K}

abbrev Ring := Four K ⧸ relationIdeal K

def qmk : Four K →ₐ[K] Ring K := Ideal.Quotient.mkₐ K _

def forward : Four K →ₐ[K] Three K :=
  aeval ![X 0, X 1,
    4 * X 0 ^ 2 * X 1 + (1 + 2 * X 0 * (X 0 ^ 2 - X 1 ^ 2)) * X 2,
    -(1 - 2 * X 0 * (X 0 ^ 2 - X 1 ^ 2)) * X 1 + (X 0 ^ 2 - X 1 ^ 2) ^ 2 * X 2]

lemma forward_relation : forward K (relation K) = 0 := by
  simp only [forward, relation, squareDifference, map_sub, map_add, map_mul, map_pow,
    map_ofNat, aeval_X, map_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma forward_vanishes : ∀ a ∈ relationIdeal K, forward K a = 0 := by
  intro a ha
  have h : relationIdeal K ≤ RingHom.ker (forward K).toRingHom := by
    rw [relationIdeal, Ideal.span_le]
    intro b hb
    rcases Set.mem_singleton_iff.mp hb with rfl
    exact forward_relation K
  exact h ha

def toThree : Ring K →ₐ[K] Three K :=
  Ideal.Quotient.liftₐ _ (forward K) (forward_vanishes K)

@[simp] lemma toThree_qmk (a : Four K) : toThree K (qmk K a) = forward K a := rfl

def backward : Three K →ₐ[K] Ring K :=
  aeval ![qmk K (X 0), qmk K (X 1),
    qmk K ((1 - 2 * X 0 * squareDifference K) * X 2 + 4 * X 0 ^ 2 * X 3)]

lemma forward_backward : (toThree K).comp (backward K) = AlgHom.id K (Three K) := by
  ext i : 1
  fin_cases i <;> simp [backward, forward, squareDifference, map_ofNat]
  ring

lemma qmk_relation : qmk K (relation K) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

lemma backward_forward : (backward K).comp (toThree K) = AlgHom.id K (Ring K) := by
  apply Ideal.Quotient.algHom_ext
  ext i : 1
  change backward K (toThree K (qmk K (X i))) = qmk K (X i)
  rw [toThree_qmk]
  fin_cases i <;> simp [forward, backward, map_ofNat]
  · have h := qmk_relation K
    simp only [relation, squareDifference, map_sub, map_add, map_mul, map_pow,
      map_ofNat, map_one] at h ⊢
    linear_combination -4 * (qmk K (X 0)) ^ 2 * h
  · have h := qmk_relation K
    simp only [relation, squareDifference, map_sub, map_add, map_mul, map_pow,
      map_ofNat, map_one] at h ⊢
    linear_combination (1 - 2 * qmk K (X 0) * (qmk K (X 0) ^ 2 - qmk K (X 1) ^ 2)) * h

/-- The zero fiber of the five-generator hypersurface presentation is affine
three-space, expressed by an isomorphism of coordinate algebras. -/
def presentationEquiv : Ring K ≃ₐ[K] Three K :=
  AlgEquiv.ofAlgHom (toThree K) (backward K) (forward_backward K) (backward_forward K)

end StableCoordinate.ZeroFiber

end

end OAI
end
end

section
section
namespace OAI

/-!
# Specializing the five-variable presentation at p = 0

This module proves, by explicit algebra maps, that specializing the hypersurface
presentation before or after imposing its defining equation gives the same
coordinate algebra.  No field, reducedness, or geometric assumptions are used.
-/

noncomputable section
namespace StableCoordinate.ZeroFiber
open MvPolynomial

variable (K : Type*) [CommRing K]

abbrev Five := MvPolynomial (Fin 5) K

def sourceX : Five K := X 1 ^ 2 - X 2 ^ 2 + X 0 * X 3

def sourceH : Five K :=
  sourceX K ^ 2 * X 3 - (1 + 2 * X 1 * sourceX K) * X 4 - X 0 * X 4 ^ 2 - X 2

def sourceIdeal : Ideal (Five K) := Ideal.span {sourceH K}
abbrev Hypersurface := Five K ⧸ sourceIdeal K

def hypersurfaceMk : Five K →ₐ[K] Hypersurface K := Ideal.Quotient.mkₐ K _

def parameterIdeal : Ideal (Hypersurface K) := Ideal.span {hypersurfaceMk K (X 0)}
abbrev SourceRing := Hypersurface K ⧸ parameterIdeal K

def sourceMk : Five K →ₐ[K] SourceRing K :=
  (Ideal.Quotient.mkₐ K (parameterIdeal K)).comp (hypersurfaceMk K)

lemma sourceMk_parameter : sourceMk K (X 0) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

lemma sourceMk_relation : sourceMk K (sourceH K) = 0 := by
  have h : hypersurfaceMk K (sourceH K) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  change Ideal.Quotient.mkₐ K (parameterIdeal K) (hypersurfaceMk K (sourceH K)) = 0
  rw [h, map_zero]

def specialize : Five K →ₐ[K] Ring K :=
  aeval ![0, qmk K (X 0), qmk K (X 1), qmk K (X 2), qmk K (X 3)]

lemma specialize_relation : specialize K (sourceH K) = 0 := by
  have h := qmk_relation K
  simpa [specialize, sourceH, sourceX, relation, squareDifference, map_ofNat] using h

lemma specialize_vanishes : ∀ a ∈ sourceIdeal K, specialize K a = 0 := by
  intro a ha
  have h : sourceIdeal K ≤ RingHom.ker (specialize K).toRingHom := by
    rw [sourceIdeal, Ideal.span_le]
    intro b hb
    rcases Set.mem_singleton_iff.mp hb with rfl
    exact specialize_relation K
  exact h ha

def specializeHypersurface : Hypersurface K →ₐ[K] Ring K :=
  Ideal.Quotient.liftₐ _ (specialize K) (specialize_vanishes K)

@[simp] lemma specializeHypersurface_mk (a : Five K) :
    specializeHypersurface K (hypersurfaceMk K a) = specialize K a := rfl

lemma specializeHypersurface_vanishes :
    ∀ a ∈ parameterIdeal K, specializeHypersurface K a = 0 := by
  intro a ha
  have h : parameterIdeal K ≤ RingHom.ker (specializeHypersurface K).toRingHom := by
    rw [parameterIdeal, Ideal.span_le]
    intro b hb
    rcases Set.mem_singleton_iff.mp hb with rfl
    simp [specialize]
  exact h ha

def specializeQuotient : SourceRing K →ₐ[K] Ring K :=
  Ideal.Quotient.liftₐ _ (specializeHypersurface K) (specializeHypersurface_vanishes K)

@[simp] lemma specializeQuotient_mk (a : Five K) :
    specializeQuotient K (sourceMk K a) = specialize K a := rfl

def includeVariables : Four K →ₐ[K] SourceRing K :=
  aeval ![sourceMk K (X 1), sourceMk K (X 2), sourceMk K (X 3), sourceMk K (X 4)]

lemma includeVariables_relation : includeVariables K (relation K) = 0 := by
  have h := sourceMk_relation K
  simp only [sourceH, sourceX, map_sub, map_add, map_mul, map_pow, map_ofNat,
    map_one] at h
  rw [sourceMk_parameter] at h
  simp only [includeVariables, relation, squareDifference, map_sub, map_add, map_mul,
    map_pow, map_ofNat, map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h

lemma includeVariables_vanishes : ∀ a ∈ relationIdeal K, includeVariables K a = 0 := by
  intro a ha
  have h : relationIdeal K ≤ RingHom.ker (includeVariables K).toRingHom := by
    rw [relationIdeal, Ideal.span_le]
    intro b hb
    rcases Set.mem_singleton_iff.mp hb with rfl
    exact includeVariables_relation K
  exact h ha

def includeQuotient : Ring K →ₐ[K] SourceRing K :=
  Ideal.Quotient.liftₐ _ (includeVariables K) (includeVariables_vanishes K)

@[simp] lemma includeQuotient_mk (a : Four K) :
    includeQuotient K (qmk K a) = includeVariables K a := rfl

lemma specialize_include :
    (specializeQuotient K).comp (includeQuotient K) = AlgHom.id K (Ring K) := by
  apply Ideal.Quotient.algHom_ext
  ext i : 1
  change specializeQuotient K (includeQuotient K (qmk K (X i))) = qmk K (X i)
  rw [includeQuotient_mk]
  fin_cases i <;> simp [includeVariables, specialize]

lemma include_specialize :
    (includeQuotient K).comp (specializeQuotient K) = AlgHom.id K (SourceRing K) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  ext i : 1
  change includeQuotient K (specializeQuotient K (sourceMk K (X i))) = sourceMk K (X i)
  rw [specializeQuotient_mk]
  fin_cases i <;> simp [specialize, includeVariables, sourceMk_parameter]

/-- Specialize `p` to zero in the hypersurface presentation. -/
def specializationEquiv : SourceRing K ≃ₐ[K] Ring K :=
  AlgEquiv.ofAlgHom (specializeQuotient K) (includeQuotient K)
    (specialize_include K) (include_specialize K)

/-- The zero fiber of the five-variable hypersurface presentation is a
three-variable polynomial algebra. -/
def sourceZeroFiberEquiv : SourceRing K ≃ₐ[K] Three K :=
  (specializationEquiv K).trans (presentationEquiv K)

end StableCoordinate.ZeroFiber

end

end OAI
end
end

section
section
namespace OAI

/-!
# Transporting the zero-fiber calculation through a polynomial presentation

The hypothesis of the helper below is a *proved algebra equivalence* to be
supplied by the matrix-change construction.  It does not assert or assume any
of the requested headline claims.
-/

noncomputable section
namespace StableCoordinate.ZeroFiber
open MvPolynomial

/-- Transport the already calculated zero fiber through a polynomial
presentation that takes the distinguished parameter to the exact polynomial.
This helper is instantiated by the explicit presentation construction. -/
def zeroFiberEquivOfPresentation
    (e : Hypersurface ℂ ≃ₐ[ℂ] R 4)
    (he : e (hypersurfaceMk ℂ (X 0)) = f) : FiberRing 0 ≃ₐ[ℂ] R 3 :=
  (Ideal.quotientEquivAlg (parameterIdeal ℂ) (fiberIdeal 0) e (by
    rw [parameterIdeal, Ideal.map_span, Set.image_singleton]
    change Ideal.span ({f - C (0 : ℂ)} : Set (R 4)) =
      Ideal.span ({e (hypersurfaceMk ℂ (X 0))} : Set (R 4))
    rw [he, map_zero, sub_zero])).symm.trans (sourceZeroFiberEquiv ℂ)

end StableCoordinate.ZeroFiber

end

end OAI
end
end

section
section
namespace OAI

/-!
# The exact polynomial has affine-three-space zero fiber

The proved matrix presentation sends its distinguished parameter to the exact
polynomial `f`.  Transporting the explicit zero-fiber coordinate algebra
isomorphism therefore completes the zero case of Proposition 2.3 without
adding any assumptions to its headline statement.
-/

noncomputable section
namespace StableCoordinate

/-- The fiber at zero of the exact degree-five polynomial is affine
three-space, expressed as an isomorphism of complex coordinate algebras. -/
def zeroFiberEquiv : FiberRing 0 ≃ₐ[ℂ] R 3 :=
  ZeroFiber.zeroFiberEquivOfPresentation
    Presentation.originalPresentation Presentation.originalPresentation_p

theorem zeroFiber_isAffineThreeSpace : IsAffineThreeSpaceFiber 0 :=
  ⟨zeroFiberEquiv⟩

end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# Principal hypersurface ideals over a field

The elementary algebraic interface used in the proof of `cor:fibers` is that two
polynomials which generate the same ideal differ by a nonzero scalar.  This
module proves that statement and its transported form under algebra maps.
-/

namespace StableCoordinate

open MvPolynomial

variable {k σ : Type*} [Field k]

/-- Equal principal ideals in a polynomial ring over a field have generators
that differ by a nonzero scalar.  This includes the zero ideal. -/
theorem eq_nonzero_scalar_mul_of_span_singleton_eq
    {f g : MvPolynomial σ k}
    (h : Ideal.span ({f} : Set (MvPolynomial σ k)) = Ideal.span {g}) :
    ∃ c : k, c ≠ 0 ∧ f = C c * g := by
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp h).symm
  obtain ⟨c, hc, hcu⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c, isUnit_iff_ne_zero.mp hc, by simpa [hcu, mul_comm] using hu.symm⟩

/-- Scalar multiples by a nonzero field element generate the same ideal. -/
theorem span_singleton_eq_of_eq_nonzero_scalar_mul
    {f g : MvPolynomial σ k} {c : k} (hc : c ≠ 0) (h : f = C c * g) :
    Ideal.span ({f} : Set (MvPolynomial σ k)) = Ideal.span {g} := by
  rw [h]
  exact Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr hc).map C) g

/-- Images of principal ideals under algebra maps are generated by the image
of the generator.  No surjectivity assumption is needed. -/
theorem map_span_singleton_algHom
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (f : A) :
    Ideal.map φ.toRingHom (Ideal.span ({f} : Set A)) = Ideal.span {φ f} := by
  rw [Ideal.map_span, Set.image_singleton]
  rfl

/-- If an algebra map takes a polynomial principal ideal to another principal
ideal, its value on the generator is a nonzero scalar multiple of the target. -/
theorem eq_nonzero_scalar_mul_of_map_span_singleton_eq
    {τ : Type*} (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    {f : MvPolynomial σ k} {g : MvPolynomial τ k}
    (h : Ideal.map φ.toRingHom (Ideal.span ({f} : Set (MvPolynomial σ k))) =
      Ideal.span {g}) :
    ∃ c : k, c ≠ 0 ∧ φ f = C c * g := by
  apply eq_nonzero_scalar_mul_of_span_singleton_eq
  simpa only [map_span_singleton_algHom] using h

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Constant affine changes of polynomial coordinates

The automorphisms in this file normalize a nonzero scalar multiple of a
coordinate and a constant translate.  They are actual algebra automorphisms
of the whole polynomial ring, with explicit polynomial inverses.
-/

namespace StableCoordinate

open MvPolynomial

section Generic

variable {k σ : Type*} [Field k]

/-- Simultaneously replace every variable `X i` by `a * X i + b`. -/
noncomputable def affineAll (a b : k) (ha : a ≠ 0) :
    MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom
    (aeval fun i => C a * X i + C b)
    (aeval fun i => C a⁻¹ * (X i - C b))
    (by
      apply algHom_ext
      intro i
      simp only [AlgHom.comp_apply, map_mul, map_sub, aeval_X, aeval_C,
        AlgHom.id_apply, MvPolynomial.algebraMap_eq]
      rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul])
    (by
      apply algHom_ext
      intro i
      simp only [AlgHom.comp_apply, map_mul, map_add, aeval_X, aeval_C,
        AlgHom.id_apply, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel])

@[simp] theorem affineAll_X (a b : k) (ha : a ≠ 0) (i : σ) :
    affineAll (σ := σ) a b ha (X i) = C a * X i + C b := by
  change (aeval fun j => C a * X j + C b) (X i) = _
  exact aeval_X _ _

@[simp] theorem affineAll_C (a b : k) (ha : a ≠ 0) (c : k) :
    affineAll (σ := σ) a b ha (C c) = C c := by
  exact (affineAll (σ := σ) a b ha).commutes c

/-- Its inverse removes the scalar and translate from every variable. -/
@[simp] theorem affineAll_symm_X (a b : k) (ha : a ≠ 0) (i : σ) :
    (affineAll (σ := σ) a b ha).symm (X i) = C a⁻¹ * (X i - C b) := by
  change (aeval fun j => C a⁻¹ * (X j - C b)) (X i) = _
  exact aeval_X _ _

/-- An ambient algebra automorphism taking a polynomial to an affine-linear
    coordinate can be normalized to take it to that variable exactly. -/
theorem exists_equiv_eq_X_of_affine
    (p : MvPolynomial σ k) (i : σ) (a b : k) (ha : a ≠ 0)
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (hφ : φ p = C a * X i + C b) :
    ∃ ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k, ψ p = X i := by
  refine ⟨φ.trans (affineAll (σ := σ) a b ha).symm, ?_⟩
  change (affineAll (σ := σ) a b ha).symm (φ p) = X i
  rw [hφ, ← affineAll_X a b ha i, AlgEquiv.symm_apply_apply]

end Generic

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# The coordinate obstruction and rectifiability of every fiber

The ambient algebra automorphisms in this file are arbitrary complex algebra
automorphisms.  In particular, there is no restriction to a chosen subgroup or
triangular form.  The scalar-image characterization keeps the nonzero scalar
which occurs when generators of two equal principal ideals are compared.
-/

namespace StableCoordinate

open MvPolynomial

/-- Rectifiability is equivalent to sending `f` to an affine-linear polynomial
in the first coordinate, with nonzero linear coefficient. -/
theorem rectifiableFiber_iff_affine_image (t : ℂ) :
    IsRectifiableFiber t ↔
      ∃ (φ : R 4 ≃ₐ[ℂ] R 4) (c : ℂ), c ≠ 0 ∧
        φ f = C c * X 0 + C t := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨c, hc, heq⟩ := eq_nonzero_scalar_mul_of_map_span_singleton_eq
      φ.toAlgHom (f := f - C t) (g := X 0) hφ
    refine ⟨φ, c, hc, ?_⟩
    have hC : φ (C t) = C t := φ.commutes t
    change φ (f - C t) = C c * X 0 at heq
    rw [map_sub, hC] at heq
    exact (sub_eq_iff_eq_add).mp heq
  · rintro ⟨φ, c, hc, heq⟩
    use φ
    unfold fiberIdeal
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span ({φ (f - C t)} : Set (R 4)) = Ideal.span {X 0}
    apply span_singleton_eq_of_eq_nonzero_scalar_mul hc
    change φ (f - C t) = C c * X 0
    have hC : φ (C t) = C t := φ.commutes t
    rw [map_sub, hC, heq, add_sub_cancel_right]

/-- For every complex level, rectifiability of the defining hypersurface ideal
is equivalent to the coordinate property of the original polynomial. -/
theorem rectifiableFiber_iff_coordinate (t : ℂ) :
    IsRectifiableFiber t ↔ IsCoordinate (by decide : 0 < 4) f := by
  rw [rectifiableFiber_iff_affine_image]
  constructor
  · rintro ⟨φ, c, hc, hφ⟩
    exact exists_equiv_eq_X_of_affine f 0 c t hc φ hφ
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.trans (affineAll (σ := Fin 4) 1 t one_ne_zero), 1, one_ne_zero, ?_⟩
    change affineAll (σ := Fin 4) 1 t one_ne_zero (φ f) = _
    rw [hφ, affineAll_X]
    rfl

/-- The four-variable coordinate obstruction forbids rectification at every
complex level, with no exclusion of zero or exceptional fibers. -/
theorem noncoordinate_implies_all_fibers_nonrectifiable
    (h : ¬ IsCoordinate (by decide : 0 < 4) f) :
    ∀ t : ℂ, ¬ IsRectifiableFiber t := by
  intro t ht
  exact h ((rectifiableFiber_iff_coordinate t).mp ht)

/-- The all-fiber geometric package follows from actual coordinate-algebra
isomorphisms and the four-variable coordinate obstruction. -/
theorem fiberPackage_of_noncoordinate_of_affine
    (h : ¬ IsCoordinate (by decide : 0 < 4) f)
    (hFibers : ∀ t : ℂ, IsAffineThreeSpaceFiber t) : FiberPackage := by
  intro t
  exact ⟨hFibers t, noncoordinate_implies_all_fibers_nonrectifiable h t⟩

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Every complex fiber of the exact polynomial

The two explicit quotient-algebra calculations cover every parameter, including
zero. Together with the noncoordinate theorem, these equivalences show that every
fiber is affine three-space and its embedding is nonrectifiable.
-/

namespace StableCoordinate

/-- Every complex fiber of the specified polynomial has the coordinate algebra
of affine three-space, with no exceptional parameters. -/
theorem all_fibers_isAffineThreeSpace :
    ∀ t : ℂ, IsAffineThreeSpaceFiber t := by
  intro t
  by_cases ht : t = 0
  · subst t
    exact zeroFiber_isAffineThreeSpace
  · exact isAffineThreeSpaceFiber_of_ne_zero t ht

/-- With the unrestricted four-variable coordinate obstruction, the already
proved all-fiber calculation supplies the entire geometric principal group. -/
theorem fiberPackage_of_noncoordinate
    (h : ¬ IsCoordinate (by decide : 0 < 4) f) : FiberPackage :=
  fiberPackage_of_noncoordinate_of_affine h all_fibers_isAffineThreeSpace

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Separation for the integer filtration

The variables are ordered `(p,s,u,F,J)`.  The integer weight is
`-exp(p) + exp(F) + exp(J)`.  This file proves the negative-weight
power-divisibility estimate, and separates every image filtration in a
Noetherian domain whenever the image of `p` is a nonunit.
-/

noncomputable section

namespace StableCoordinate
namespace Filtration

open MvPolynomial

/-- The source weight `(-1,0,0,1,1)` on exponent vectors. -/
def monomialWeight : (Fin 5 →₀ ℕ) →+ ℤ where
  toFun e := (e 3 : ℤ) + (e 4 : ℤ) - (e 0 : ℤ)
  map_zero' := by simp
  map_add' e f := by simp; omega

@[simp] theorem monomialWeight_apply (e : Fin 5 →₀ ℕ) :
    monomialWeight e = (e 3 : ℤ) + (e 4 : ℤ) - (e 0 : ℤ) := rfl

/-- A monomial of weight at most `-r` has at least `r` factors of `p`. -/
theorem exponent_zero_ge_of_weight_le_neg {e : Fin 5 →₀ ℕ} {r : ℕ}
    (h : monomialWeight e ≤ -(r : ℤ)) : r ≤ e 0 := by
  simp only [monomialWeight_apply] at h
  omega

variable (K : Type*) [CommRing K]

/-- The span of the monomials of integer source weight at most `d`. -/
def piece (d : ℤ) : Submodule K (MvPolynomial (Fin 5) K) :=
  Submodule.span K {q | ∃ e, monomialWeight e ≤ d ∧ q = monomial e 1}

/-- The source filtration is increasing. -/
theorem piece_mono : Monotone (piece K) := by
  intro d e hde
  apply Submodule.span_mono
  rintro q ⟨m, hm, rfl⟩
  exact ⟨m, hm.trans hde, rfl⟩

/-- Every negative-weight monomial is divisible by the corresponding power of `p`. -/
theorem pow_X_zero_dvd_monomial {e : Fin 5 →₀ ℕ} {r : ℕ}
    (h : monomialWeight e ≤ -(r : ℤ)) (c : K) :
    (X (0 : Fin 5) : MvPolynomial (Fin 5) K) ^ r ∣ monomial e c := by
  rw [X_pow_eq_monomial, monomial_dvd_monomial]
  refine ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.mpr (exponent_zero_ge_of_weight_le_neg h)

/-- The negative source piece is contained in the principal ideal `(p^r)`. -/
theorem piece_neg_le_span_pow (r : ℕ) :
    piece K (-(r : ℤ)) ≤
      (Ideal.span {((X (0 : Fin 5) : MvPolynomial (Fin 5) K) ^ r)}).restrictScalars K := by
  apply Submodule.span_le.mpr
  rintro q ⟨e, he, rfl⟩
  exact Ideal.mem_span_singleton.mpr (pow_X_zero_dvd_monomial K he 1)

/-- A monomial belongs to its assigned filtration piece. -/
theorem monomial_mem_piece {e : Fin 5 →₀ ℕ} {d : ℤ}
    (h : monomialWeight e ≤ d) (c : K) : monomial e c ∈ piece K d := by
  have hm : monomial e (1 : K) ∈ piece K d :=
    Submodule.subset_span ⟨e, h, rfl⟩
  simpa only [smul_monomial, smul_eq_mul, mul_one] using (piece K d).smul_mem c hm

/-- Membership can equivalently be tested on the support. -/
theorem mem_piece_iff {q : MvPolynomial (Fin 5) K} {d : ℤ} :
    q ∈ piece K d ↔ ∀ e ∈ q.support, monomialWeight e ≤ d := by
  classical
  constructor
  · intro hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨e, he, rfl⟩ := hq
      intro m hm
      have hm' : m = e := Finset.mem_singleton.mp (support_monomial_subset hm)
      simpa [hm'] using he
    | zero => simp
    | add q r hq hr ihq ihr =>
      intro e he
      rcases Finset.mem_union.mp (support_add he) with he | he
      · exact ihq e he
      · exact ihr e he
    | smul c q hq ihq =>
      intro e he
      exact ihq e (support_smul he)
  · intro hq
    rw [q.as_sum]
    apply Submodule.sum_mem
    intro e he
    exact monomial_mem_piece K (hq e he) _

/-- Exhaustiveness of the filtration on the five-variable polynomial ring. -/
theorem exists_mem_piece (q : MvPolynomial (Fin 5) K) :
    ∃ d : ℤ, q ∈ piece K d := by
  classical
  refine ⟨(q.support.sup fun e => (monomialWeight e).toNat : ℕ), mem_piece_iff K |>.mpr ?_⟩
  intro e he
  have hsup : (monomialWeight e).toNat ≤ q.support.sup (fun e => (monomialWeight e).toNat) :=
    Finset.le_sup (f := fun e => (monomialWeight e).toNat) he
  omega

/-- The constant one has weight zero. -/
theorem one_mem_piece : (1 : MvPolynomial (Fin 5) K) ∈ piece K 0 := by
  simpa only [monomial_zero', C_1] using
    (monomial_mem_piece K (e := 0) (d := 0) (by simp) 1)

/-- Multiplication adds filtration indices, including negative indices. -/
theorem mul_mem_piece {q r : MvPolynomial (Fin 5) K} {d e : ℤ}
    (hq : q ∈ piece K d) (hr : r ∈ piece K e) : q * r ∈ piece K (d + e) := by
  classical
  induction hq, hr using Submodule.span_induction₂ with
  | mem_mem q r hq hr =>
    obtain ⟨m, hm, rfl⟩ := hq
    obtain ⟨n, hn, rfl⟩ := hr
    rw [monomial_mul_monomial]
    apply monomial_mem_piece
    simpa only [map_add] using add_le_add hm hn
  | zero_left => simp
  | zero_right => simp
  | add_left q r s hq hr hs ihq ihr =>
    rw [add_mul]
    exact (piece K _).add_mem ihq ihr
  | add_right q r s hq hr hs ihr ihs =>
    rw [mul_add]
    exact (piece K _).add_mem ihr ihs
  | smul_left c q r hq hr ihr =>
    rw [smul_mul_assoc]
    exact (piece K _).smul_mem c ihr
  | smul_right c q r hq hr ihr =>
    rw [mul_smul_comm]
    exact (piece K _).smul_mem c ihr

instance : SetLike.GradedMonoid (piece K) where
  one_mem := one_mem_piece K
  mul_mem := fun _ _ _ _ hq hr => mul_mem_piece K hq hr

instance : IsRingFiltration (piece K) (fun d => piece K (d - 1)) :=
  IsRingFiltration.mk_int _ (piece_mono K)

variable {K}
variable {A : Type*} [CommRing A] [Algebra K A]

/-- The image filtration under a polynomial presentation.  In particular this
is the quotient filtration when `φ` is an ideal quotient homomorphism. -/
def imagePiece (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (d : ℤ) : Submodule K A :=
  (piece K d).map φ.toLinearMap

/-- The image filtration is increasing. -/
theorem imagePiece_mono (φ : MvPolynomial (Fin 5) K →ₐ[K] A) :
    Monotone (imagePiece φ) := by
  intro d e hde
  exact Submodule.map_mono (piece_mono K hde)

/-- A surjective polynomial presentation gives an exhaustive image filtration. -/
theorem exists_mem_imagePiece (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
    (hφ : Function.Surjective φ) (a : A) : ∃ d : ℤ, a ∈ imagePiece φ d := by
  obtain ⟨q, rfl⟩ := hφ a
  obtain ⟨d, hd⟩ := exists_mem_piece K q
  exact ⟨d, q, hd, rfl⟩

/-- A source generator belongs to the piece specified by its weight. -/
theorem X_mem_piece (i : Fin 5) :
    (X i : MvPolynomial (Fin 5) K) ∈ piece K (monomialWeight (Finsupp.single i 1)) := by
  exact monomial_mem_piece K le_rfl 1

/-- The negative degree of the distinguished variable is available before
separation or identification of the associated graded ring. -/
theorem X_zero_mem_piece_neg_one :
    (X (0 : Fin 5) : MvPolynomial (Fin 5) K) ∈ piece K (-1) := by
  simpa [monomialWeight] using (X_mem_piece (K := K) 0)

/-- The image of the distinguished variable belongs to degree `-1`. -/
theorem image_X_zero_mem_neg_one (φ : MvPolynomial (Fin 5) K →ₐ[K] A) :
    φ (X 0) ∈ imagePiece φ (-1) :=
  ⟨X 0, X_zero_mem_piece_neg_one, rfl⟩

/-- The image filtration is multiplicative. -/
theorem mul_mem_imagePiece (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
    {a b : A} {d e : ℤ} (ha : a ∈ imagePiece φ d) (hb : b ∈ imagePiece φ e) :
    a * b ∈ imagePiece φ (d + e) := by
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hb
  exact ⟨q * r, mul_mem_piece K hq hr, map_mul φ q r⟩

instance (φ : MvPolynomial (Fin 5) K →ₐ[K] A) : SetLike.GradedMonoid (imagePiece φ) where
  one_mem := ⟨1, one_mem_piece K, map_one φ⟩
  mul_mem := fun _ _ _ _ ha hb => mul_mem_imagePiece φ ha hb

instance (φ : MvPolynomial (Fin 5) K →ₐ[K] A) :
    IsRingFiltration (imagePiece φ) (fun d => imagePiece φ (d - 1)) :=
  IsRingFiltration.mk_int _ (imagePiece_mono φ)

/-- Divisibility survives the polynomial presentation. -/
theorem pow_dvd_of_mem_imagePiece_neg (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
    {r : ℕ} {a : A} (ha : a ∈ imagePiece φ (-(r : ℤ))) :
    φ (X 0) ^ r ∣ a := by
  obtain ⟨q, hq, rfl⟩ := ha
  have hdiv : (X (0 : Fin 5) : MvPolynomial (Fin 5) K) ^ r ∣ q :=
    Ideal.mem_span_singleton.mp (piece_neg_le_span_pow K r hq)
  simpa only [map_pow, AlgHom.toLinearMap_apply] using map_dvd φ hdiv

/-- Krull intersection separates the image filtration.  No claim that every
image has this property is made: the noetherian-domain and nonunit hypotheses
are explicit and must be supplied by a polynomial-presentation theorem. -/
theorem eq_zero_of_mem_all_imagePieces [IsNoetherianRing A] [IsDomain A]
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hp : ¬ IsUnit (φ (X 0)))
    {a : A} (ha : ∀ d : ℤ, a ∈ imagePiece φ d) : a = 0 := by
  let I : Ideal A := Ideal.span {φ (X 0)}
  have hI : I ≠ ⊤ := by
    simpa only [I, ne_eq, Ideal.span_singleton_eq_top] using hp
  have hmem : a ∈ ⨅ r : ℕ, I ^ r := by
    apply Ideal.mem_iInf.mpr
    intro r
    change a ∈ (Ideal.span {φ (X 0)}) ^ r
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (pow_dvd_of_mem_imagePiece_neg φ (ha (-(r : ℤ))))
  rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI] at hmem
  exact hmem

/-- Equivalent submodule-valued statement of separation. -/
theorem iInf_imagePiece_eq_bot [IsNoetherianRing A] [IsDomain A]
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hp : ¬ IsUnit (φ (X 0))) :
    (⨅ d : ℤ, imagePiece φ d) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  exact eq_zero_of_mem_all_imagePieces φ hp ((Submodule.mem_iInf _).mp ha)

end Filtration
end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# The associated graded algebra via the extended Rees algebra

For an increasing integer filtration `F`, the Rees algebra consists of Laurent
polynomials whose coefficient at `d` belongs to `F d`.  Its quotient by `T`
is the associated graded algebra.  This construction supplies an actual ring,
including negative filtration indices, without treating the associated-graded
algebra or its multiplicative structure as an assumed interface.
-/

namespace StableCoordinate.FilteredRees

open AddMonoidAlgebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (F : ℤ → Submodule k A) [SetLike.GradedMonoid F]

/-- The extended Rees algebra with integer-indexed, increasing convention. -/
noncomputable def rees : Subalgebra k (LaurentPolynomial A) where
  carrier := {p | ∀ d, p.coeff d ∈ F d}
  zero_mem' := by intro d; exact (F d).zero_mem
  one_mem' := by
    intro d
    by_cases hd : d = 0
    · subst d
      simpa only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same] using SetLike.one_mem_graded F
    · simpa only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (Ne.symm hd)] using (F d).zero_mem
  add_mem' hp hq := by
    intro d
    exact (F d).add_mem (hp d) (hq d)
  mul_mem' {p q} hp hq := by
    intro d
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    apply (F d).sum_mem
    intro i hi
    apply (F d).sum_mem
    intro j hj
    split_ifs with hij
    · simpa only [← hij] using SetLike.mul_mem_graded (hp i) (hq j)
    · exact (F d).zero_mem
  algebraMap_mem' r := by
    intro d
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul_apply]
    by_cases hd : d = 0
    · subst d
      simpa only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same] using (F 0).smul_mem r (SetLike.one_mem_graded F)
    · simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right (Ne.symm hd), smul_zero, Submodule.zero_mem]

@[simp] theorem mem_rees (p : LaurentPolynomial A) :
    p ∈ rees F ↔ ∀ d, p.coeff d ∈ F d := Iff.rfl

/-- A homogeneous element of the Rees algebra. -/
noncomputable def homogeneous (d : ℤ) (a : F d) : rees F :=
  ⟨AddMonoidAlgebra.single d (a : A), by
    intro i
    by_cases hi : d = i
    · subst i
      simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using a.property
    · simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hi] using (F i).zero_mem⟩

@[simp] theorem homogeneous_coe (d : ℤ) (a : F d) :
    (homogeneous F d a : LaurentPolynomial A) = AddMonoidAlgebra.single d (a : A) := rfl

/-- The positive Laurent parameter lies in the Rees algebra by monotonicity. -/
noncomputable def parameter (hmono : Monotone F) : rees F :=
  homogeneous F 1 ⟨1, hmono (by decide : (0 : ℤ) ≤ 1) (SetLike.one_mem_graded F)⟩

@[simp] theorem parameter_coe (hmono : Monotone F) :
    (parameter F hmono : LaurentPolynomial A) = AddMonoidAlgebra.single 1 1 := rfl

noncomputable def parameterIdeal (hmono : Monotone F) : Ideal (rees F) :=
  Ideal.span {parameter F hmono}

/-- The genuine associated graded algebra, modeled as the Rees special fiber. -/
abbrev Gr (hmono : Monotone F) := rees F ⧸ parameterIdeal F hmono

/-- The class of `a` in degree `d`. -/
noncomputable def initial (hmono : Monotone F) (d : ℤ) (a : F d) : Gr F hmono :=
  Ideal.Quotient.mk (parameterIdeal F hmono) (homogeneous F d a)

/-- A homogeneous class vanishes precisely when its representative is in the
previous filtration step.  In particular, minimal-degree representatives have
nonzero initial forms even when the degree is negative. -/
theorem initial_eq_zero_iff (hmono : Monotone F) (d : ℤ) (a : F d) :
    initial F hmono d a = 0 ↔ (a : A) ∈ F (d - 1) := by
  change Ideal.Quotient.mk (parameterIdeal F hmono) (homogeneous F d a) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, parameterIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩
    have he := congrArg (fun p : rees F => (p : LaurentPolynomial A).coeff d) hq
    have hae : (a : A) = (q : LaurentPolynomial A).coeff (d - 1) := by
      change (AddMonoidAlgebra.single d (a : A)).coeff d =
        (AddMonoidAlgebra.single 1 1 * (q : LaurentPolynomial A)).coeff d at he
      rw [AddMonoidAlgebra.coeff_single_mul_apply] at he
      simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul,
        sub_eq_add_neg, add_comm] using he
    rw [hae]
    exact q.property (d - 1)
  · intro ha
    refine ⟨homogeneous F (d - 1) ⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    change AddMonoidAlgebra.single d (a : A) =
      AddMonoidAlgebra.single 1 1 * AddMonoidAlgebra.single (d - 1) (a : A)
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    omega


/-- Every Rees element is the finite sum of its homogeneous coefficients. -/
theorem rees_eq_sum (p : rees F) :
    p = ∑ d ∈ (p : LaurentPolynomial A).coeff.support,
      homogeneous F d ⟨(p : LaurentPolynomial A).coeff d, p.property d⟩ := by
  apply Subtype.ext
  change (p : LaurentPolynomial A) = (rees F).val
    (∑ d ∈ (p : LaurentPolynomial A).coeff.support,
      homogeneous F d ⟨(p : LaurentPolynomial A).coeff d, p.property d⟩)
  rw [map_sum]
  exact (AddMonoidAlgebra.sum_coeff_single (p : LaurentPolynomial A)).symm

/-- Addition of initial forms within one degree. -/
theorem initial_add (hmono : Monotone F) (d : ℤ) (a b : F d) :
    initial F hmono d (a + b) = initial F hmono d a + initial F hmono d b := by
  rw [initial, initial, initial, ← map_add]
  congr 1
  apply Subtype.ext
  exact AddMonoidAlgebra.single_add d (a : A) (b : A)

end StableCoordinate.FilteredRees

end OAI
end
end

section
section
namespace OAI

/-!
# The polynomial map onto the actual associated graded algebra

For the source's exact integer weight and the quotient/image filtration,
this file constructs the algebra map from the five-variable polynomial ring
to the Rees special fiber and proves surjectivity. No identification of the
associated graded ring is assumed.
-/

namespace StableCoordinate.GradedPresentationMap

open MvPolynomial
open Filtration FilteredRees

noncomputable section

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (φ : MvPolynomial (Fin 5) k →ₐ[k] A)

abbrev imageGr := Gr (imagePiece φ) (imagePiece_mono φ)

/-- A variable as a member of its assigned image-filtration piece. -/
def variableElement (i : Fin 5) :
    imagePiece φ (monomialWeight (Finsupp.single i 1)) :=
  ⟨φ (X i), X i, X_mem_piece i, rfl⟩

/-- The homogeneous polynomial map into the extended Rees algebra. -/
def reesMap : MvPolynomial (Fin 5) k →ₐ[k] rees (imagePiece φ) :=
  aeval fun i => homogeneous (imagePiece φ)
    (monomialWeight (Finsupp.single i 1)) (variableElement φ i)

/-- The natural ring map from the source polynomial ring into the actual
associated graded algebra. -/
def gradedMap : MvPolynomial (Fin 5) k →ₐ[k] imageGr φ :=
  (Ideal.Quotient.mkₐ k (parameterIdeal (imagePiece φ) (imagePiece_mono φ))).comp (reesMap φ)

@[simp] theorem gradedMap_X (i : Fin 5) :
    gradedMap φ (X i) = initial (imagePiece φ) (imagePiece_mono φ)
      (monomialWeight (Finsupp.single i 1)) (variableElement φ i) := by
  simp [gradedMap, reesMap, initial]

theorem monomialWeight_single (i : Fin 5) (n : ℕ) :
    monomialWeight (Finsupp.single i n) =
      (n : ℤ) * monomialWeight (Finsupp.single i 1) := by
  fin_cases i <;> simp [monomialWeight]

/-- A monomial as a member of its assigned image-filtration piece. -/
def monomialElement (e : Fin 5 →₀ ℕ) (c : k) :
    imagePiece φ (monomialWeight e) :=
  ⟨φ (monomial e c), monomial e c, monomial_mem_piece k le_rfl c, rfl⟩

/-- The Rees map preserves each monomial with its exact integer weight. -/
theorem reesMap_monomial_coe (e : Fin 5 →₀ ℕ) (c : k) :
    (reesMap φ (monomial e c) : LaurentPolynomial A) =
      AddMonoidAlgebra.single (monomialWeight e) (φ (monomial e c)) := by
  induction e using Finsupp.induction with
  | zero =>
      rw [monomial_zero', map_zero, algHom_C, algHom_C]
      rfl
  | single_add i n e hi hn ih =>
      rw [add_comm (Finsupp.single i n) e, monomial_add_single,
        map_mul, map_pow]
      change (reesMap φ (monomial e c) : LaurentPolynomial A) *
        (reesMap φ (X i) : LaurentPolynomial A) ^ n = _
      rw [ih]
      rw [map_add, monomialWeight_single i n]
      simp only [reesMap, aeval_X, homogeneous_coe, variableElement,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
        nsmul_eq_mul]
      congr 1
      simp only [map_mul, map_pow]

/-- Exact formula for the homogeneous symbol of every source monomial. -/
theorem gradedMap_monomial (e : Fin 5 →₀ ℕ) (c : k) :
    gradedMap φ (monomial e c) =
      initial (imagePiece φ) (imagePiece_mono φ) (monomialWeight e)
        (monomialElement φ e c) := by
  change Ideal.Quotient.mk _ (reesMap φ (monomial e c)) =
    Ideal.Quotient.mk _ (homogeneous _ _ _)
  congr 1
  apply Subtype.ext
  exact reesMap_monomial_coe φ e c

/-- The exact coefficient formula, useful for identifying the kernel of
the polynomial map degree by degree. -/
theorem reesMap_coeff (p : MvPolynomial (Fin 5) k) (d : ℤ) :
    (reesMap φ p : LaurentPolynomial A).coeff d =
      φ (∑ e ∈ p.support, if monomialWeight e = d then monomial e (p.coeff e) else 0) := by
  classical
  have hp : reesMap φ p = ∑ e ∈ p.support, reesMap φ (monomial e (p.coeff e)) := by
    rw [← map_sum]
    exact congrArg (reesMap φ) p.as_sum
  rw [hp]
  change ((rees (imagePiece φ)).val
    (∑ e ∈ p.support, reesMap φ (monomial e (p.coeff e)))).coeff d = _
  rw [map_sum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  change (reesMap φ (monomial e (p.coeff e)) : LaurentPolynomial A).coeff d = _
  rw [reesMap_monomial_coe]
  by_cases h : monomialWeight e = d <;>
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, h,
      ite_true, if_true, ite_false, if_false, map_zero]

/-- A homogeneous source polynomial has precisely its expected Rees symbol. -/
theorem reesMap_coe_of_homogeneous (p : MvPolynomial (Fin 5) k) (d : ℤ)
    (hp : ∀ e ∈ p.support, monomialWeight e = d) :
    (reesMap φ p : LaurentPolynomial A) = AddMonoidAlgebra.single d (φ p) := by
  classical
  have he : reesMap φ p = ∑ e ∈ p.support, reesMap φ (monomial e (p.coeff e)) := by
    rw [← map_sum]
    exact congrArg (reesMap φ) p.as_sum
  rw [he]
  change (rees (imagePiece φ)).val
    (∑ e ∈ p.support, reesMap φ (monomial e (p.coeff e))) = _
  rw [map_sum]
  calc
    ∑ e ∈ p.support, (reesMap φ (monomial e (p.coeff e)) : LaurentPolynomial A) =
        ∑ e ∈ p.support, AddMonoidAlgebra.single d (φ (monomial e (p.coeff e))) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [reesMap_monomial_coe, hp e he]
    _ = AddMonoidAlgebra.single d (φ p) := by
      change (∑ e ∈ p.support,
        (AddMonoidAlgebra.singleAddHom d) (φ (monomial e (p.coeff e)))) =
          (AddMonoidAlgebra.singleAddHom d) (φ p)
      rw [← map_sum (AddMonoidAlgebra.singleAddHom d), ← map_sum]
      exact congrArg (fun q => AddMonoidAlgebra.single d (φ q)) p.as_sum.symm

/-- The natural map on any homogeneous polynomial equals the homogeneous
initial form represented by its image under the presentation. -/
theorem gradedMap_of_homogeneous (p : MvPolynomial (Fin 5) k) (d : ℤ)
    (hp : ∀ e ∈ p.support, monomialWeight e = d) :
    gradedMap φ p = initial (imagePiece φ) (imagePiece_mono φ) d
      ⟨φ p, p, (mem_piece_iff k).mpr (fun e he => (hp e he).le), rfl⟩ := by
  change Ideal.Quotient.mk _ (reesMap φ p) = Ideal.Quotient.mk _ (homogeneous _ _ _)
  congr 1
  apply Subtype.ext
  exact reesMap_coe_of_homogeneous φ p d hp

/-- The homogeneous symbol is linear within a fixed filtration degree. -/
def initialLinear (d : ℤ) : imagePiece φ d →ₗ[k] imageGr φ where
  toFun := initial (imagePiece φ) (imagePiece_mono φ) d
  map_add' a b := initial_add (imagePiece φ) (imagePiece_mono φ) d a b
  map_smul' c a := by
    change (Ideal.Quotient.mkₐ k _) (homogeneous _ d (c • a)) =
      c • (Ideal.Quotient.mkₐ k _) (homogeneous _ d a)
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    exact (AddMonoidAlgebra.smul_single c d (a : A)).symm

/-- The presentation map restricted to one source filtration piece. -/
def imagePieceMap (d : ℤ) : piece k d →ₗ[k] imagePiece φ d where
  toFun p := ⟨φ p, p, p.property, rfl⟩
  map_add' p q := Subtype.ext (map_add φ (p : MvPolynomial (Fin 5) k) q)
  map_smul' c p := Subtype.ext (map_smul φ c (p : MvPolynomial (Fin 5) k))

/-- A source polynomial of weight at most `d` has a degree-`d` symbol. -/
def sourceInitial (d : ℤ) : piece k d →ₗ[k] imageGr φ :=
  (initialLinear φ d).comp (imagePieceMap φ d)

@[simp] theorem sourceInitial_apply (d : ℤ) (p : piece k d) :
    sourceInitial φ d p = initial (imagePiece φ) (imagePiece_mono φ) d
      ⟨φ p, p, p.property, rfl⟩ := rfl

/-- Every source monomial symbol is in the range of the polynomial map;
symbols placed in a strictly larger degree vanish. -/
theorem sourceInitial_monomial_mem_range (e : Fin 5 →₀ ℕ) (c : k)
    (d : ℤ) (h : monomialWeight e ≤ d) :
    sourceInitial φ d ⟨monomial e c, monomial_mem_piece k h c⟩ ∈
      (gradedMap φ).range := by
  by_cases he : monomialWeight e = d
  · subst d
    exact ⟨monomial e c, gradedMap_monomial φ e c⟩
  · have hl : monomialWeight e ≤ d - 1 := by omega
    have hz : sourceInitial φ d ⟨monomial e c, monomial_mem_piece k h c⟩ = 0 := by
      rw [sourceInitial_apply, initial_eq_zero_iff]
      exact ⟨monomial e c, monomial_mem_piece k hl c, rfl⟩
    rw [hz]
    exact (gradedMap φ).range.zero_mem

/-- Linear maps out of a span can be tested on its specified generators. -/
private theorem linear_span_range
    {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module k M] [Module k N] (s : Set M) (L : Submodule.span k s →ₗ[k] N)
    (S : Submodule k N)
    (h : ∀ (p : M) (hp : p ∈ s), L ⟨p, Submodule.subset_span hp⟩ ∈ S)
    (p : Submodule.span k s) : L p ∈ S := by
  rcases p with ⟨p, hp⟩
  induction hp using Submodule.span_induction with
  | mem p hp => exact h p hp
  | zero =>
      change L 0 ∈ S
      rw [map_zero]
      exact S.zero_mem
  | add p q hp hq ihp ihq =>
      change L (⟨p, hp⟩ + ⟨q, hq⟩) ∈ S
      rw [map_add]
      exact S.add_mem ihp ihq
  | smul c p hp ihp =>
      change L (c • ⟨p, hp⟩) ∈ S
      rw [map_smul]
      exact S.smul_mem c ihp

/-- Every symbol of a polynomial in a source filtration piece is in range. -/
theorem sourceInitial_mem_range (d : ℤ) (p : piece k d) :
    sourceInitial φ d p ∈ (gradedMap φ).range := by
  apply linear_span_range (k := k) _ (sourceInitial φ d)
    (gradedMap φ).range.toSubmodule _ p
  rintro q ⟨e, he, rfl⟩
  exact sourceInitial_monomial_mem_range φ e 1 d he

/-- Every homogeneous class of the actual image filtration is in range. -/
theorem initial_mem_range (d : ℤ) (a : imagePiece φ d) :
    initial (imagePiece φ) (imagePiece_mono φ) d a ∈ (gradedMap φ).range := by
  rcases a with ⟨a, ha⟩
  rcases ha with ⟨p, hp, rfl⟩
  exact sourceInitial_mem_range φ d ⟨p, hp⟩

/-- The source polynomial map onto the actual associated graded algebra is
surjective. This uses only the image filtration, not a proposed presentation. -/
theorem gradedMap_surjective : Function.Surjective (gradedMap φ) := by
  intro z
  apply (AlgHom.mem_range (gradedMap φ)).mp
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [rees_eq_sum (imagePiece φ) p, map_sum]
  apply Subalgebra.sum_mem
  intro d hd
  exact initial_mem_range φ d _

end

end StableCoordinate.GradedPresentationMap

end OAI
end
end

section
section
namespace OAI

/-!
# Coefficientwise vanishing in an associated graded algebra

The principal Rees ideal `(T)` consists precisely of Laurent polynomials whose
coefficient in degree `d` belongs to `F (d-1)`.  This gives an actual
coefficientwise kernel test for the Rees model, including negative degrees.
-/

namespace StableCoordinate.FilteredRees

open AddMonoidAlgebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (F : ℤ → Submodule k A) [SetLike.GradedMonoid F]

/-- The complete defining-ideal membership criterion for the Rees special fiber. -/
theorem mem_parameterIdeal_iff (hmono : Monotone F) (p : rees F) :
    p ∈ parameterIdeal F hmono ↔
      ∀ d : ℤ, (p : LaurentPolynomial A).coeff d ∈ F (d - 1) := by
  rw [parameterIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq⟩ d
    have he := congrArg (fun p : rees F => (p : LaurentPolynomial A).coeff d) hq
    have hae : (p : LaurentPolynomial A).coeff d =
        (q : LaurentPolynomial A).coeff (d - 1) := by
      change (p : LaurentPolynomial A).coeff d =
        (AddMonoidAlgebra.single 1 1 * (q : LaurentPolynomial A)).coeff d at he
      rw [AddMonoidAlgebra.coeff_single_mul_apply] at he
      simpa only [one_mul, sub_eq_add_neg, add_comm] using he
    rw [hae]
    exact q.property (d - 1)
  · intro hp
    let q : rees F := ⟨AddMonoidAlgebra.single (-1) 1 * (p : LaurentPolynomial A), by
      intro d
      rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      have hd := hp (1 + d)
      simpa only [neg_neg, show (1 : ℤ) + d - 1 = d by omega] using hd⟩
    refine ⟨q, ?_⟩
    apply Subtype.ext
    change (p : LaurentPolynomial A) = AddMonoidAlgebra.single 1 1 *
      (AddMonoidAlgebra.single (-1) 1 * (p : LaurentPolynomial A))
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single]
    simp only [add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def, one_mul]

/-- A Rees representative vanishes in the associated graded algebra iff each
coefficient has dropped one filtration step. -/
theorem quotient_mk_eq_zero_iff (hmono : Monotone F) (p : rees F) :
    Ideal.Quotient.mk (parameterIdeal F hmono) p = 0 ↔
      ∀ d : ℤ, (p : LaurentPolynomial A).coeff d ∈ F (d - 1) := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_parameterIdeal_iff]

end StableCoordinate.FilteredRees

end OAI
end
end

section
section
namespace OAI

/-!
# Highest components for integer-weighted polynomials

The weights may be negative. These lemmas give the top-product identity needed
in §3 for the initial ideal of a principal hypersurface relation.
-/

namespace StableCoordinate
namespace WeightedInitial

open MvPolynomial

variable {σ K : Type*} [CommSemiring K]

/-- Every monomial appearing in `p` has integer weight at most `d`. -/
def Bounded (w : σ → ℤ) (p : MvPolynomial σ K) (d : ℤ) : Prop :=
  ∀ m : σ →₀ ℕ, p.coeff m ≠ 0 → Finsupp.weight w m ≤ d

lemma bounded_zero (w : σ → ℤ) (d : ℤ) : Bounded w (0 : MvPolynomial σ K) d := by
  intro m hm
  simp at hm

lemma Bounded.mono {w : σ → ℤ} {p : MvPolynomial σ K} {d e : ℤ}
    (hp : Bounded w p d) (hde : d ≤ e) : Bounded w p e :=
  fun m hm => (hp m hm).trans hde

lemma Bounded.add {w : σ → ℤ} {p q : MvPolynomial σ K} {d : ℤ}
    (hp : Bounded w p d) (hq : Bounded w q d) : Bounded w (p + q) d := by
  intro m hm
  rw [MvPolynomial.coeff_add] at hm
  by_cases hpm : p.coeff m = 0
  · exact hq m (by simpa [hpm] using hm)
  · exact hp m hpm

lemma Bounded.mul {w : σ → ℤ} {p q : MvPolynomial σ K} {d e : ℤ}
    (hp : Bounded w p d) (hq : Bounded w q e) : Bounded w (p * q) (d + e) := by
  classical
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨⟨a,b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have ha : p.coeff a ≠ 0 := left_ne_zero_of_mul hterm
  have hb : q.coeff b ≠ 0 := right_ne_zero_of_mul hterm
  have hab' : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [← hab', map_add]
  exact add_le_add (hp a ha) (hq b hb)

/-- The bounded polynomials form the usual weighted filtration submodule. -/
def boundedSubmodule (w : σ → ℤ) (d : ℤ) : Submodule K (MvPolynomial σ K) where
  carrier := {p | Bounded w p d}
  zero_mem' := bounded_zero w d
  add_mem' := fun hp hq => hp.add hq
  smul_mem' := by
    intro c p hp m hm
    rw [coeff_smul] at hm
    exact hp m (right_ne_zero_of_mul hm)

/-- A monomial has the expected weight bound, with arbitrary coefficient. -/
lemma bounded_monomial (w : σ → ℤ) (m : σ →₀ ℕ) (c : K) {d : ℤ}
    (hm : Finsupp.weight w m ≤ d) : Bounded w (monomial m c) d := by
  intro a ha
  have hw := isWeightedHomogeneous_monomial w m c rfl ha
  exact hw.le.trans hm

/-- The coefficientwise filtration agrees with the span-of-monomials definition. -/
theorem boundedSubmodule_eq_span (w : σ → ℤ) (d : ℤ) :
    boundedSubmodule (K := K) w d = Submodule.span K
      {p | ∃ m : σ →₀ ℕ, Finsupp.weight w m ≤ d ∧ p = monomial m (1 : K)} := by
  classical
  apply le_antisymm
  · intro p hp
    change Bounded w p d at hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro m hm
    have hsingle : monomial m (1 : K) ∈ Submodule.span K
        {p | ∃ m : σ →₀ ℕ, Finsupp.weight w m ≤ d ∧ p = monomial m (1 : K)} :=
      Submodule.subset_span ⟨m, hp m (mem_support_iff.mp hm), rfl⟩
    simpa only [smul_monomial, smul_eq_mul, mul_one] using
      Submodule.smul_mem _ (p.coeff m) hsingle
  · apply Submodule.span_le.mpr
    rintro p ⟨m, hm, rfl⟩
    exact bounded_monomial w m 1 hm

/-- The highest possible component of a product is the product of the respective
highest possible components. This does not assume their nonvanishing. -/
theorem component_mul_of_bounded {w : σ → ℤ} {p q : MvPolynomial σ K} {d e : ℤ}
    (hp : Bounded w p d) (hq : Bounded w q e) :
    weightedHomogeneousComponent w (d + e) (p * q) =
      weightedHomogeneousComponent w d p * weightedHomogeneousComponent w e q := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  rw [Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  have hab' : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  by_cases ha : p.coeff a = 0
  · simp [ha]
  by_cases hb : q.coeff b = 0
  · simp [hb]
  have hap := hp a ha
  have hbq := hq b hb
  have hweight : Finsupp.weight w a + Finsupp.weight w b = Finsupp.weight w m := by
    rw [← map_add, hab']
  have hiff : Finsupp.weight w m = d + e ↔
      Finsupp.weight w a = d ∧ Finsupp.weight w b = e := by omega
  by_cases hma : Finsupp.weight w a = d <;>
    by_cases hmb : Finsupp.weight w b = e <;> simp [hiff, hma, hmb]

/-- A component strictly above a bound vanishes. -/
lemma component_eq_zero_of_bounded {w : σ → ℤ} {p : MvPolynomial σ K} {d e : ℤ}
    (hp : Bounded w p d) (hde : d < e) : weightedHomogeneousComponent w e p = 0 := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hm
  · by_contra hc
    have := hp m hc
    omega
  · rfl

/-- Every nonzero polynomial has a highest integer-weight component. -/
theorem exists_top {w : σ → ℤ} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ d : ℤ, Bounded w p d ∧ weightedHomogeneousComponent w d p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (Finsupp.weight w) hs
  refine ⟨Finsupp.weight w m, ?_, ?_⟩
  · intro a ha
    exact hmax a (mem_support_iff.mpr ha)
  · intro h
    have heq := congrArg (fun q : MvPolynomial σ K => q.coeff m) h
    simp only [coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero] at heq
    exact (mem_support_iff.mp hm) heq

/-- A bound with a nonzero component is exactly the weighted total degree. -/
theorem degree_eq_of_top {w : σ → ℤ} {p : MvPolynomial σ K} {d : ℤ}
    (hb : Bounded w p d) (ht : weightedHomogeneousComponent w d p ≠ 0) :
    weightedTotalDegree' w p = (d : WithBot ℤ) := by
  apply le_antisymm
  · rw [weightedTotalDegree', Finset.sup_le_iff]
    intro m hm
    exact WithBot.coe_le_coe.mpr (hb m (mem_support_iff.mp hm))
  · obtain ⟨m, hm⟩ := exists_coeff_ne_zero ht
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hmd
    · have hb' := Finset.le_sup (f := fun a => (Finsupp.weight w a : WithBot ℤ))
        (mem_support_iff.mpr hm)
      simpa only [weightedTotalDegree', hmd] using hb'
    · exact (hm rfl).elim

section Domain
variable [NoZeroDivisors K]

/-- Nonzero top components multiply to a nonzero top component over a domain. -/
theorem top_mul {w : σ → ℤ} {p q : MvPolynomial σ K} {d e : ℤ}
    (hp : Bounded w p d) (hq : Bounded w q e)
    (htp : weightedHomogeneousComponent w d p ≠ 0)
    (htq : weightedHomogeneousComponent w e q ≠ 0) :
    Bounded w (p * q) (d + e) ∧
      weightedHomogeneousComponent w (d + e) (p * q) ≠ 0 := by
  refine ⟨hp.mul hq, ?_⟩
  rw [component_mul_of_bounded hp hq]
  exact mul_ne_zero htp htq

end Domain

section Ring
variable {A : Type*} [CommRing A]

lemma Bounded.neg {w : σ → ℤ} {p : MvPolynomial σ A} {d : ℤ}
    (hp : Bounded w p d) : Bounded w (-p) d := by
  intro m hm
  rw [coeff_neg, neg_ne_zero] at hm
  exact hp m hm

lemma Bounded.sub {w : σ → ℤ} {p q : MvPolynomial σ A} {d : ℤ}
    (hp : Bounded w p d) (hq : Bounded w q d) : Bounded w (p - q) d := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Removing the top component lowers an integer weight bound by at least one. -/
theorem bounded_sub_top {w : σ → ℤ} {p : MvPolynomial σ A} {d : ℤ}
    (hp : Bounded w p d) :
    Bounded w (p - weightedHomogeneousComponent w d p) (d - 1) := by
  classical
  intro m hm
  rw [coeff_sub, coeff_weightedHomogeneousComponent] at hm
  by_cases hmd : Finsupp.weight w m = d
  · simp [hmd] at hm
  · simp only [ite_eq_right hmd, sub_zero] at hm
    have hle := hp m hm
    omega

end Ring

end WeightedInitial
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# The homogeneous kernel criterion for a principal filtered quotient

A homogeneous polynomial disappears in the associated graded quotient by `(H)`
exactly when it is divisible by the highest component of `H`. The statement is
expressed in terms of representatives of lower weight; it thus supplies the
kernel computation independently of a particular associated-graded construction.
-/

namespace StableCoordinate
namespace WeightedInitial

open MvPolynomial

variable {σ K : Type*} [CommRing K] [IsDomain K]

omit [IsDomain K] in
lemma bounded_of_homogeneous {w : σ → ℤ} {p : MvPolynomial σ K} {d : ℤ}
    (hp : IsWeightedHomogeneous w p d) : Bounded w p d :=
  fun _ hm => (hp hm).le

omit [IsDomain K] in
lemma top_sub_lower {w : σ → ℤ} {p r : MvPolynomial σ K} {d : ℤ}
    (hp : IsWeightedHomogeneous w p d) (hr : Bounded w r (d - 1)) :
    weightedHomogeneousComponent w d (p - r) = p := by
  rw [map_sub, weightedHomogeneousComponent_eq_self hp,
    component_eq_zero_of_bounded hr (by omega), sub_zero]

/-- The homogeneous representative criterion for the kernel of the associated
-graded map from a weighted polynomial ring modulo one relation. -/
theorem homogeneous_quotient_kernel_iff
    (w : σ → ℤ) (H : MvPolynomial σ K) (e : ℤ)
    (hH : Bounded w H e) (hHt : weightedHomogeneousComponent w e H ≠ 0)
    {p : MvPolynomial σ K} {d : ℤ} (hp : IsWeightedHomogeneous w p d) :
    (∃ r : MvPolynomial σ K, Bounded w r (d - 1) ∧
      p - r ∈ Ideal.span ({H} : Set (MvPolynomial σ K))) ↔
    p ∈ Ideal.span ({weightedHomogeneousComponent w e H} : Set (MvPolynomial σ K)) := by
  classical
  by_cases hp0 : p = 0
  · subst p
    constructor
    · intro _
      exact Ideal.zero_mem _
    · intro _
      exact ⟨0, bounded_zero w _, by simp⟩
  constructor
  · rintro ⟨r, hr, hpr⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hpr
    have hprtop : weightedHomogeneousComponent w d (p - r) ≠ 0 := by
      rw [top_sub_lower hp hr]
      exact hp0
    have hqr : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      rw [hq, map_zero] at hprtop
      exact hprtop rfl
    obtain ⟨t, hqt, hqtop⟩ := exists_top (w := w) hqr
    obtain ⟨hprod, hprodtop⟩ := top_mul hH hqt hHt hqtop
    have hprbound : Bounded w (p - r) d :=
      (bounded_of_homogeneous hp).sub (hr.mono (by omega))
    have hde : d = e + t := by
      apply WithBot.coe_injective
      calc
        (d : WithBot ℤ) = weightedTotalDegree' w (p - r) :=
          (degree_eq_of_top hprbound hprtop).symm
        _ = weightedTotalDegree' w (H * q) := congrArg _ hq
        _ = ((e + t : ℤ) : WithBot ℤ) := degree_eq_of_top hprod hprodtop
    apply Ideal.mem_span_singleton.mpr
    refine ⟨weightedHomogeneousComponent w t q, ?_⟩
    calc
      p = weightedHomogeneousComponent w d (p - r) := (top_sub_lower hp hr).symm
      _ = weightedHomogeneousComponent w (e + t) (H * q) := by rw [hq, hde]
      _ = _ := component_mul_of_bounded hH hqt
  · intro hpmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hpmem
    have hq0 : q ≠ 0 := by
      intro hh
      rw [hh, mul_zero] at hq
      exact hp0 hq
    obtain ⟨t, hqt, hqtop⟩ := exists_top (w := w) hq0
    have hhom : IsWeightedHomogeneous w (weightedHomogeneousComponent w e H) e :=
      weightedHomogeneousComponent_isWeightedHomogeneous e H
    have htopself : weightedHomogeneousComponent w e
        (weightedHomogeneousComponent w e H) = weightedHomogeneousComponent w e H :=
      weightedHomogeneousComponent_eq_self hhom
    have htopself_ne : weightedHomogeneousComponent w e
        (weightedHomogeneousComponent w e H) ≠ 0 := by rwa [htopself]
    obtain ⟨hprod, hprodtop⟩ :=
      top_mul (bounded_of_homogeneous hhom) hqt htopself_ne hqtop
    have hde : d = e + t := by
      apply WithBot.coe_injective
      calc
        (d : WithBot ℤ) = weightedTotalDegree' w p :=
          (hp.weighted_total_degree hp0).symm
        _ = weightedTotalDegree' w (weightedHomogeneousComponent w e H * q) := congrArg _ hq
        _ = ((e + t : ℤ) : WithBot ℤ) := degree_eq_of_top hprod hprodtop
    have hptop : p = weightedHomogeneousComponent w e H * weightedHomogeneousComponent w t q := by
      calc
        p = weightedHomogeneousComponent w d p := (weightedHomogeneousComponent_eq_self hp).symm
        _ = weightedHomogeneousComponent w (e + t)
              (weightedHomogeneousComponent w e H * q) := by rw [hq, hde]
        _ = _ := by rw [component_mul_of_bounded (bounded_of_homogeneous hhom) hqt, htopself]
    let r := p - H * weightedHomogeneousComponent w t q
    refine ⟨r, ?_, ?_⟩
    · have hb := (bounded_sub_top hH).mul
        (bounded_of_homogeneous (weightedHomogeneousComponent_isWeightedHomogeneous t q))
      have hr : r = -((H - weightedHomogeneousComponent w e H) *
          weightedHomogeneousComponent w t q) := by
        dsimp [r]
        rw [hptop]
        ring
      rw [hr]
      have heq : e - 1 + t = d - 1 := by omega
      simpa only [heq] using hb.neg
    · apply Ideal.mem_span_singleton.mpr
      refine ⟨weightedHomogeneousComponent w t q, ?_⟩
      dsimp [r]
      ring

end WeightedInitial
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Kernel of the polynomial map to a principal weighted associated graded algebra

The proof connects three concrete calculations:
* coefficientwise vanishing in the Rees special fiber;
* the exact lower-representative criterion for a homogeneous polynomial;
* degreewise membership in a homogeneous principal ideal.

No associated-graded domain assumption or unproved initial-ideal identification
is used in this kernel computation.
-/

noncomputable section

namespace StableCoordinate.GradedPresentationKernel

open MvPolynomial WeightedInitial

variable {k σ A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Membership in the actual image of the weighted filtration is precisely the
existence of a bounded polynomial representative. -/
theorem mem_boundedImage_iff (w : σ → ℤ)
    (φ : MvPolynomial σ k →ₐ[k] A) (p : MvPolynomial σ k) (d : ℤ) :
    φ p ∈ (boundedSubmodule w d).map φ.toLinearMap ↔
      ∃ r : MvPolynomial σ k, Bounded w r d ∧ φ r = φ p := Iff.rfl

/-- A homogeneous polynomial maps one filtration step lower exactly when it
belongs to the ideal generated by the top component of the defining relation. -/
theorem homogeneous_image_mem_lower_iff [IsDomain k]
    (w : σ → ℤ) (φ : MvPolynomial σ k →ₐ[k] A)
    (F : ℤ → Submodule k A)
    (hF : ∀ (p : MvPolynomial σ k) (d : ℤ),
      φ p ∈ F d ↔ ∃ r : MvPolynomial σ k, Bounded w r d ∧ φ r = φ p)
    (H : MvPolynomial σ k) (e : ℤ)
    (hH : Bounded w H e) (hHt : weightedHomogeneousComponent w e H ≠ 0)
    (hker : RingHom.ker φ.toRingHom = Ideal.span ({H} : Set (MvPolynomial σ k)))
    {p : MvPolynomial σ k} {d : ℤ} (hp : IsWeightedHomogeneous w p d) :
    φ p ∈ F (d - 1) ↔
      p ∈ Ideal.span ({weightedHomogeneousComponent w e H} : Set (MvPolynomial σ k)) := by
  rw [hF p (d - 1), ← homogeneous_quotient_kernel_iff w H e hH hHt hp]
  constructor
  · rintro ⟨r, hr, heq⟩
    refine ⟨r, hr, ?_⟩
    rw [← hker, RingHom.mem_ker]
    change φ (p - r) = 0
    rw [map_sub, heq, sub_self]
  · rintro ⟨r, hr, hpr⟩
    refine ⟨r, hr, ?_⟩
    rw [← hker, RingHom.mem_ker] at hpr
    change φ (p - r) = 0 at hpr
    rw [map_sub, sub_eq_zero] at hpr
    exact hpr.symm

/-- Top components generate a homogeneous principal ideal, including for
arbitrary integer weights. -/
theorem top_principal_mem_iff (w : σ → ℤ) (H p : MvPolynomial σ k) (e : ℤ) :
    p ∈ Ideal.span ({weightedHomogeneousComponent w e H} : Set (MvPolynomial σ k)) ↔
      ∀ d : ℤ, weightedHomogeneousComponent w d p ∈
        Ideal.span ({weightedHomogeneousComponent w e H} : Set (MvPolynomial σ k)) := by
  let := weightedGradedAlgebra k w
  apply mem_iff_weightedHomogeneousComponent_mem
  apply Ideal.homogeneous_span
  intro q hq
  have hq' : q = weightedHomogeneousComponent w e H := Set.mem_singleton_iff.mp hq
  subst q
  exact ⟨e, weightedHomogeneousComponent_isWeightedHomogeneous e H⟩

/-- Exact kernel theorem for a polynomial-to-Rees construction whose coefficients
are the images of weighted homogeneous components.  The `hF` and `hcoeff`
arguments are compatibility identities for the constructed maps, not
assumptions about the principal theorem. -/
theorem kernel_eq_top_principal [IsDomain k]
    (w : σ → ℤ) (φ : MvPolynomial σ k →ₐ[k] A)
    (F : ℤ → Submodule k A) [SetLike.GradedMonoid F] (hmono : Monotone F)
    (hF : ∀ (p : MvPolynomial σ k) (d : ℤ),
      φ p ∈ F d ↔ ∃ r : MvPolynomial σ k, Bounded w r d ∧ φ r = φ p)
    (H : MvPolynomial σ k) (e : ℤ)
    (hH : Bounded w H e) (hHt : weightedHomogeneousComponent w e H ≠ 0)
    (hker : RingHom.ker φ.toRingHom = Ideal.span ({H} : Set (MvPolynomial σ k)))
    (ψ : MvPolynomial σ k →ₐ[k] FilteredRees.rees F)
    (hcoeff : ∀ (p : MvPolynomial σ k) (d : ℤ),
      ((ψ p : FilteredRees.rees F) : LaurentPolynomial A).coeff d =
        φ (weightedHomogeneousComponent w d p)) :
    RingHom.ker ((Ideal.Quotient.mkₐ k (FilteredRees.parameterIdeal F hmono)).comp ψ).toRingHom =
      Ideal.span ({weightedHomogeneousComponent w e H} : Set (MvPolynomial σ k)) := by
  ext p
  change Ideal.Quotient.mk (FilteredRees.parameterIdeal F hmono) (ψ p) = 0 ↔ _
  rw [FilteredRees.quotient_mk_eq_zero_iff]
  simp_rw [hcoeff]
  calc
    (∀ d : ℤ, φ (weightedHomogeneousComponent w d p) ∈ F (d - 1)) ↔
        ∀ d : ℤ, weightedHomogeneousComponent w d p ∈
          Ideal.span ({weightedHomogeneousComponent w e H} : Set (MvPolynomial σ k)) := by
      apply forall_congr'
      intro d
      exact homogeneous_image_mem_lower_iff w φ F hF H e hH hHt hker
        (weightedHomogeneousComponent_isWeightedHomogeneous d p)
    _ ↔ p ∈ Ideal.span ({weightedHomogeneousComponent w e H} : Set (MvPolynomial σ k)) :=
      (top_principal_mem_iff w H p e).symm

end StableCoordinate.GradedPresentationKernel

end

end OAI
end
end

section
section
namespace OAI

/-!
# Principal initial ideals for integer-weighted polynomial rings

This module uses the canonical weighted-product API to prove that the ideal of
leading relations of a principal polynomial ideal is generated by the leading
form of its generator.  The weights are arbitrary integers.
-/

namespace StableCoordinate.WeightedInitial

noncomputable section

open MvPolynomial

variable {σ R : Type*} [CommRing R]
variable {w : σ → ℤ} {p q : MvPolynomial σ R} {d e : ℤ}

/-- `d` is the largest weight of a nonzero polynomial, including negative weights. -/
def IsTopDegree (w : σ → ℤ) (p : MvPolynomial σ R) (d : ℤ) : Prop :=
  Bounded w p d ∧ weightedHomogeneousComponent w d p ≠ 0

variable [NoZeroDivisors R]


end
end StableCoordinate.WeightedInitial

end OAI
end
end

section
section
namespace OAI

/-!
# Exact rings in the noncoordinate obstruction

These transparent definitions fix the independent variables and relations in
Sections 2–5 of the paper. The relations define the quadric and determinant
rings used to obstruct polynomial coordinateness.
-/

namespace StableCoordinate.Obstruction

open MvPolynomial

abbrev P (k : Type*) [CommRing k] (n : ℕ) := MvPolynomial (Fin n) k

variable (k : Type*) [CommRing k]

/-- The source's determinant invariant in `k[p,s,u,F,J]`. -/
noncomputable def xP : P k 5 := X 1 ^ 2 - X 2 ^ 2 + X 0 * X 3

/-- Highest weighted part of the source hypersurface equation. -/
noncomputable def Hstar : P k 5 :=
  xP k ^ 2 * X 3 - (1 + 2 * X 1 * xP k) * X 4 - X 0 * X 4 ^ 2

noncomputable def H : P k 5 := Hstar k - X 2
noncomputable def idealA : Ideal (P k 5) := Ideal.span {H k}
noncomputable def idealG : Ideal (P k 5) := Ideal.span {Hstar k}
abbrev A := P k 5 ⧸ idealA k
abbrev G := P k 5 ⧸ idealG k

/-- Generator images of the original polynomial presentation. -/
noncomputable def aX (i : Fin 5) : A k := Ideal.Quotient.mk (idealA k) (X i)
/-- Generator images of the weighted degeneration presentation. -/
noncomputable def gX (i : Fin 5) : G k := Ideal.Quotient.mk (idealG k) (X i)

noncomputable def quadricRelation : P k 4 := X 0 * X 1 - X 2 * (X 2 + 1)
noncomputable def idealB : Ideal (P k 4) := Ideal.span {quadricRelation k}
abbrev B := P k 4 ⧸ idealB k
/-- Quadric variables `x,y,z,u`, in this order. -/
noncomputable def bX (i : Fin 4) : B k := Ideal.Quotient.mk (idealB k) (X i)

noncomputable def determinantRelation : P k 5 := X 0 * X 3 - X 2 * X 1 - 1
noncomputable def idealC : Ideal (P k 5) := Ideal.span {determinantRelation k}
abbrev C := P k 5 ⧸ idealC k
/-- Determinant-ring variables `a,d,b,c,u`, in this order. -/
noncomputable def cX (i : Fin 5) : C k := Ideal.Quotient.mk (idealC k) (X i)

noncomputable def sB : B k := bX k 1 - bX k 0 * (bX k 0 + bX k 3 ^ 2)
noncomputable def f0 : B k := bX k 0 - sB k ^ 2 + bX k 3 ^ 2
noncomputable def g0 : B k := bX k 2 - sB k * bX k 0
noncomputable def I : Ideal (B k) := Ideal.span {f0 k, g0 k}
noncomputable def v : C k := cX k 0 ^ 3 * cX k 2 + cX k 0 ^ 2 * cX k 4 ^ 2 - cX k 1 ^ 2

/-- The exact negative integer weights on the presentation variables. -/
def presentationWeight : Fin 5 → ℤ := ![-1, 0, 0, 1, 1]
/-- Fiber weights on `a,d,b,c,u`; these encode fiber scaling. -/
def fiberWeight : Fin 5 → ℤ := ![1, 1, -1, -1, 0]
/-- The second, auxiliary grading used only in the rigidity argument. -/
def auxiliaryWeight : Fin 5 → ℤ := ![0, 1, -1, 0, 1]

@[simp] theorem mk_H : Ideal.Quotient.mk (idealA k) (H k) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton (H k))

@[simp] theorem mk_Hstar : Ideal.Quotient.mk (idealG k) (Hstar k) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton (Hstar k))

theorem b_relation : bX k 0 * bX k 1 - bX k 2 * (bX k 2 + 1) = 0 := by
  have h : Ideal.Quotient.mk (idealB k) (quadricRelation k) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton (quadricRelation k))
  simpa [quadricRelation, bX] using h

theorem c_relation : cX k 0 * cX k 3 - cX k 2 * cX k 1 - 1 = 0 := by
  have h : Ideal.Quotient.mk (idealC k) (determinantRelation k) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton (determinantRelation k))
  simpa [determinantRelation, cX] using h

end StableCoordinate.Obstruction

end OAI
end
end

section
section
namespace OAI

/-!
# The exact leading relation for the negative-degree presentation

These lemmas check the elementary input to Section 3 of the source:
`Hstar` has integer weighted degree one for weights `(-1,0,0,1,1)`,
is not divisible by `p`, and none of the five generator classes vanishes
in its principal quotient.  The source polynomial `H` has degree-one
component exactly `Hstar`.  No associated-graded identification is assumed.
-/

noncomputable section
namespace StableCoordinate.Obstruction
variable (k : Type*) [CommRing k]
open MvPolynomial
variable [Nontrivial k]
/-- Reduction at `p=s=u=F=0, J=1` shows `p ∤ Hstar`. -/
theorem p_not_dvd_Hstar : ¬ (X 0 : P k 5) ∣ Hstar k := by
  intro h
  have he := map_dvd (MvPolynomial.eval ![(0:k),0,0,0,1]) h
  simp [Hstar, xP] at he

/-- Each coordinate has a point on `Hstar=0` where it is one. -/
theorem Hstar_not_dvd_X (i : Fin 5) : ¬ Hstar k ∣ (X i : P k 5) := by
  fin_cases i
  · intro h
    have he := map_dvd (MvPolynomial.eval ![(1:k),0,0,0,0]) h
    simp [Hstar, xP] at he
  · intro h
    have he := map_dvd (MvPolynomial.eval ![(0:k),1,0,0,0]) h
    simp [Hstar, xP] at he
  · intro h
    have he := map_dvd (MvPolynomial.eval ![(0:k),0,1,0,0]) h
    simp [Hstar, xP] at he
  · intro h
    have he := map_dvd (MvPolynomial.eval ![(0:k),0,0,1,0]) h
    simp [Hstar, xP] at he
  · intro h
    have he := map_dvd (MvPolynomial.eval ![(-1:k),0,0,0,1]) h
    simp [Hstar, xP] at he

/-- The five named generators in the graded presentation remain nonzero. -/
theorem gX_ne_zero (i : Fin 5) : gX k i ≠ 0 := by
  intro h
  apply Hstar_not_dvd_X k i
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

end StableCoordinate.Obstruction

namespace StableCoordinate.Obstruction
open MvPolynomial
variable (k : Type*) [CommRing k]

/-- Homogeneity is preserved by subtraction over a ring. -/
theorem weighted_sub {σ : Type*} {w : σ → ℤ} {f g : MvPolynomial σ k} {n : ℤ}
    (hf : f.IsWeightedHomogeneous w n) (hg : g.IsWeightedHomogeneous w n) :
    (f - g).IsWeightedHomogeneous w n :=
  (weightedHomogeneousSubmodule k w n).sub_mem hf hg

/-- The determinant invariant has presentation weight zero. -/
theorem xP_homogeneous : (xP k).IsWeightedHomogeneous presentationWeight 0 := by
  have hp := isWeightedHomogeneous_X k presentationWeight (0 : Fin 5)
  have hs := isWeightedHomogeneous_X k presentationWeight (1 : Fin 5)
  have hu := isWeightedHomogeneous_X k presentationWeight (2 : Fin 5)
  have hF := isWeightedHomogeneous_X k presentationWeight (3 : Fin 5)
  have hs2 : ((X 1 : P k 5)^2).IsWeightedHomogeneous presentationWeight 0 := by
    simpa [presentationWeight] using hs.pow 2
  have hu2 : ((X 2 : P k 5)^2).IsWeightedHomogeneous presentationWeight 0 := by
    simpa [presentationWeight] using hu.pow 2
  have hpF : ((X 0 : P k 5) * X 3).IsWeightedHomogeneous presentationWeight 0 := by
    simpa [presentationWeight] using hp.mul hF
  exact (weighted_sub k hs2 hu2).add hpF

/-- The highest relation is homogeneous of presentation weight one. -/
theorem Hstar_homogeneous : (Hstar k).IsWeightedHomogeneous presentationWeight 1 := by
  have hp := isWeightedHomogeneous_X k presentationWeight (0 : Fin 5)
  have hs := isWeightedHomogeneous_X k presentationWeight (1 : Fin 5)
  have hF := isWeightedHomogeneous_X k presentationWeight (3 : Fin 5)
  have hJ := isWeightedHomogeneous_X k presentationWeight (4 : Fin 5)
  have hx := xP_homogeneous k
  have hfirst : (((xP k)^2) * X 3).IsWeightedHomogeneous presentationWeight 1 := by
    simpa [presentationWeight] using (hx.pow 2).mul hF
  have hmid : ((1 + 2 * X 1 * xP k) * X 4).IsWeightedHomogeneous presentationWeight 1 := by
    have ht : (2 * (X 1 : P k 5) * xP k).IsWeightedHomogeneous presentationWeight 0 := by
      simpa only [map_ofNat, presentationWeight, Matrix.cons_val_one, Matrix.cons_val_zero,
        zero_add] using ((hs.C_mul (2 : k)).mul hx)
    simpa [presentationWeight] using ((isWeightedHomogeneous_one k presentationWeight).add ht).mul hJ
  have hlast : ((X 0 : P k 5) * (X 4)^2).IsWeightedHomogeneous presentationWeight 1 := by
    simpa [presentationWeight] using hp.mul (hJ.pow 2)
  exact weighted_sub k (weighted_sub k hfirst hmid) hlast

/-- The degree-one component of the original relation is exactly `Hstar`. -/
theorem H_degree_one_component :
    weightedHomogeneousComponent presentationWeight 1 (H k) = Hstar k := by
  unfold H
  rw [map_sub, (Hstar_homogeneous k).weightedHomogeneousComponent_same]
  have hu : (X 2 : P k 5).IsWeightedHomogeneous presentationWeight 0 := by
    simpa [presentationWeight] using isWeightedHomogeneous_X k presentationWeight (2 : Fin 5)
  rw [hu.weightedHomogeneousComponent_ne (1 : ℤ) (by decide), sub_zero]

end StableCoordinate.Obstruction

namespace StableCoordinate.Obstruction

open MvPolynomial
variable (k : Type*) [CommRing k]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The principal ideal of the highest relation is homogeneous for the
source's actual integer grading, including its negative weight. -/
theorem idealG_homogeneous :
    (idealG k).IsHomogeneous (weightedHomogeneousSubmodule k presentationWeight) := by
  apply Ideal.homogeneous_span
  intro q hq
  simp only [Set.mem_singleton_iff] at hq
  subst q
  exact ⟨1, Hstar_homogeneous k⟩

end StableCoordinate.Obstruction

end

end OAI
end
end

section
section
namespace OAI

/-!
# The exact initial relation of the source hypersurface

For the five independent variables `p,s,u,F,J`, with integer weights
`(-1,0,0,1,1)`, this file proves that the initial ideal of `(H)` is exactly
`(Hstar)`. It also gives the actual homogeneous kernel criterion in terms of
the quotient rings `A` and `G`, without assuming an associated-graded isomorphism.
-/

namespace StableCoordinate.PrincipalInitialRelation

noncomputable section

open MvPolynomial WeightedInitial Obstruction

variable (k : Type*) [CommRing k]

/-- The original relation has no monomials above weight one. -/
theorem H_bounded : Bounded presentationWeight (H k) 1 := by
  unfold H
  apply (bounded_of_homogeneous (Hstar_homogeneous k)).sub
  have hu : (X 2 : P k 5).IsWeightedHomogeneous presentationWeight 0 := by
    simpa [presentationWeight] using isWeightedHomogeneous_X k presentationWeight (2 : Fin 5)
  exact (bounded_of_homogeneous hu).mono (by omega)

/-- The original relation has actual highest integer weight one. -/
theorem H_isTopDegree [Nontrivial k] : IsTopDegree presentationWeight (H k) 1 := by
  refine ⟨H_bounded k, ?_⟩
  rw [H_degree_one_component k]
  intro hzero
  exact p_not_dvd_Hstar k (hzero ▸ dvd_zero _)

variable [IsDomain k]

end
end StableCoordinate.PrincipalInitialRelation

end OAI
end
end

section
section
namespace OAI

/-!
# The actual associated graded presentation for the source hypersurface

This identifies the Rees special fiber of the source quotient filtration with
the exact degeneration ring `Obstruction.G`, with its independent generators.
-/

noncomputable section

namespace StableCoordinate.AssociatedGradedPresentation

open MvPolynomial Obstruction WeightedInitial Filtration GradedPresentationMap

/-- The two source-weight APIs describe precisely the same integer weight. -/
theorem monomialWeight_eq_weight :
    Filtration.monomialWeight = Finsupp.weight presentationWeight := by
  apply Finsupp.addHom_ext
  intro i n
  rw [Finsupp.weight_single]
  fin_cases i <;> simp [Filtration.monomialWeight, presentationWeight ]

variable (k : Type*) [CommRing k]

/-- The span-of-monomials source filtration agrees with the coefficientwise
weighted filtration used to establish the leading-relation theorem. -/
theorem piece_eq_boundedSubmodule (d : ℤ) :
    Filtration.piece k d = boundedSubmodule presentationWeight d := by
  rw [boundedSubmodule_eq_span]
  simp only [Filtration.piece, monomialWeight_eq_weight]

variable {k}
variable {A : Type*} [CommRing A] [Algebra k A]

/-- Every bounded image representative criterion is now proved for the actual
source filtration, rather than assumed for an abstract filtered algebra. -/
theorem imagePiece_mem_iff (φ : P k 5 →ₐ[k] A) (p : P k 5) (d : ℤ) :
    φ p ∈ imagePiece φ d ↔
      ∃ r : P k 5, Bounded presentationWeight r d ∧ φ r = φ p := by
  rw [imagePiece, piece_eq_boundedSubmodule]
  exact GradedPresentationKernel.mem_boundedImage_iff presentationWeight φ p d


/-- The coefficient of the actual source Rees map is the image of the matching
weighted homogeneous component. -/
theorem reesMap_coeff_weighted (φ : P k 5 →ₐ[k] A) (p : P k 5) (d : ℤ) :
    (reesMap φ p : LaurentPolynomial A).coeff d =
      φ (weightedHomogeneousComponent presentationWeight d p) := by
  classical
  rw [reesMap_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  simp only [monomialWeight_eq_weight]

variable (k)

/-- The actual polynomial presentation map of the source hypersurface. -/
abbrev quotientMap : P k 5 →ₐ[k] Obstruction.A k := Ideal.Quotient.mkₐ k (idealA k)

/-- The actual Rees associated graded algebra of the source image filtration. -/
abbrev associatedGraded := imageGr (quotientMap k)

/-- The actual polynomial map onto the source's associated graded algebra. -/
abbrev gradedPresentationMap : P k 5 →ₐ[k] associatedGraded k :=
  gradedMap (quotientMap k)

variable [IsDomain k]


/-- The full kernel of the actual polynomial map is exactly `(Hstar)`. -/
theorem gradedPresentation_ker :
    RingHom.ker (gradedPresentationMap k).toRingHom = idealG k := by
  have h := GradedPresentationKernel.kernel_eq_top_principal presentationWeight
    (quotientMap k) (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k))
    (imagePiece_mem_iff (quotientMap k)) (H k) 1
    (PrincipalInitialRelation.H_isTopDegree k).1
    (PrincipalInitialRelation.H_isTopDegree k).2
    (by exact Ideal.Quotient.mkₐ_ker k (idealA k))
    (reesMap (quotientMap k)) (reesMap_coeff_weighted (quotientMap k))
  simpa only [gradedPresentationMap, gradedMap, idealG, H_degree_one_component k] using h

/-- The complete concrete associated-graded presentation, with no graded-domain
or source-presentation hypothesis added. -/
def associatedGradedEquiv : Obstruction.G k ≃ₐ[k] associatedGraded k :=
  (Ideal.quotientEquivAlgOfEq k (gradedPresentation_ker k).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (gradedMap_surjective (quotientMap k)))

@[simp]
theorem associatedGradedEquiv_mk (p : P k 5) :
    associatedGradedEquiv k (Ideal.Quotient.mk (idealG k) p) =
      gradedPresentationMap k p := by
  rfl

/-- The presentation equivalence preserves the designated generator symbols. -/
@[simp]
theorem associatedGradedEquiv_gX (i : Fin 5) :
    associatedGradedEquiv k (gX k i) =
      FilteredRees.initial (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k))
        (monomialWeight (Finsupp.single i 1)) (variableElement (quotientMap k) i) := by
  rw [gX, associatedGradedEquiv_mk]
  exact gradedMap_X (quotientMap k) i

end StableCoordinate.AssociatedGradedPresentation

end

end OAI
end
end

section
section
namespace OAI

/-!
# Grading a quotient by a homogeneous ideal

The manuscript uses two integer gradings on a determinant hypersurface.  This
module constructs the grading on a quotient from the grading on the original
algebra; homogeneity of the defining ideal is a proved input, not a new
assumption on a headline theorem.
-/

noncomputable section

namespace StableCoordinate.HomogeneousQuotient

open DirectSum

variable {ι k A : Type*} [DecidableEq ι] [AddMonoid ι]
  [CommRing k] [CommRing A] [Algebra k A]
  (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] (I : Ideal A)

/-- Images of homogeneous pieces in the actual ideal quotient. -/
def piece (i : ι) : Submodule k (A ⧸ I) :=
  (𝒜 i).map (Ideal.Quotient.mkₐ k I).toLinearMap

/-- The quotient map, restricted to one homogeneous piece. -/
def pieceMap (i : ι) : 𝒜 i →ₗ[k] piece 𝒜 I i :=
  LinearMap.codRestrict _
    ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (𝒜 i).subtype)
    (fun x ↦ ⟨x, x.2, rfl⟩)

omit [DecidableEq ι] [AddMonoid ι] [GradedAlgebra 𝒜] in
@[simp]
theorem coe_pieceMap (i : ι) (x : 𝒜 i) :
    (pieceMap 𝒜 I i x : A ⧸ I) = Ideal.Quotient.mk I (x : A) := rfl

/-- Decompose upstairs, then apply the quotient map to every component. -/
def decomposeBefore : A →ₗ[k] ⨁ i, piece 𝒜 I i :=
  (DirectSum.lmap (pieceMap 𝒜 I)).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

@[simp]
theorem decomposeBefore_apply (a : A) (i : ι) :
    (decomposeBefore 𝒜 I a i : A ⧸ I) =
      Ideal.Quotient.mk I (DirectSum.decompose 𝒜 a i : A) := rfl

variable (hI : I.IsHomogeneous 𝒜)

include hI

/-- Homogeneity is exactly what permits componentwise decomposition to descend. -/
theorem ideal_le_ker_decomposeBefore :
    I.restrictScalars k ≤ LinearMap.ker (decomposeBefore 𝒜 I) := by
  intro a ha
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  change Ideal.Quotient.mk I (DirectSum.decompose 𝒜 a i : A) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI i ha)

/-- The decomposition map on the quotient. -/
def decomposeQuotient : (A ⧸ I) →ₗ[k] ⨁ i, piece 𝒜 I i where
  toFun := Quotient.lift (decomposeBefore 𝒜 I) (fun a b hab ↦ by
    apply sub_eq_zero.mp
    rw [← map_sub (decomposeBefore 𝒜 I) a b]
    exact ideal_le_ker_decomposeBefore 𝒜 I hI ((Submodule.quotientRel_def I).mp hab))
  map_add' := by
    rintro ⟨a⟩ ⟨b⟩
    exact map_add (decomposeBefore 𝒜 I) a b
  map_smul' := by
    rintro r ⟨a⟩
    exact map_smul (decomposeBefore 𝒜 I) r a

@[simp]
theorem decomposeQuotient_mk (a : A) :
    decomposeQuotient 𝒜 I hI (Ideal.Quotient.mk I a) = decomposeBefore 𝒜 I a := rfl

omit hI in
/-- Recomposition of the descended homogeneous pieces is the quotient map. -/
theorem recompose_decomposeBefore :
    (DirectSum.coeLinearMap (piece 𝒜 I)).comp (decomposeBefore 𝒜 I) =
      (Ideal.Quotient.mkₐ k I).toLinearMap := by
  apply DirectSum.decompose_lhom_ext 𝒜
  intro i
  apply LinearMap.ext
  intro x
  simp [decomposeBefore, DirectSum.decomposeLinearEquiv_apply_coe]

/-- The descended decomposition has the expected left inverse. -/
theorem recompose_decomposeQuotient :
    (DirectSum.coeLinearMap (piece 𝒜 I)).comp (decomposeQuotient 𝒜 I hI) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn' x ?_
  intro a
  exact DFunLike.congr_fun (recompose_decomposeBefore 𝒜 I) a

/-- The descended decomposition has the expected right inverse. -/
theorem decomposeQuotient_recompose :
    (decomposeQuotient 𝒜 I hI).comp (DirectSum.coeLinearMap (piece 𝒜 I)) =
      LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro y
  obtain ⟨a, ha, hay⟩ := y.2
  have hy : y = pieceMap 𝒜 I i ⟨a, ha⟩ := Subtype.ext hay.symm
  subst y
  have hdecomp : DirectSum.decomposeLinearEquiv 𝒜 a =
      DirectSum.lof k ι (fun i ↦ 𝒜 i) i ⟨a, ha⟩ :=
    DirectSum.decomposeLinearEquiv_apply_coe 𝒜 i ⟨a, ha⟩
  simp [decomposeBefore, hdecomp]

/-- A quotient by a homogeneous ideal has a direct-sum decomposition. -/
@[implicit_reducible]
def decomposition : DirectSum.Decomposition (piece 𝒜 I) :=
  DirectSum.Decomposition.ofLinearMap (piece 𝒜 I) (decomposeQuotient 𝒜 I hI)
    (recompose_decomposeQuotient 𝒜 I hI) (decomposeQuotient_recompose 𝒜 I hI)

/-- Multiplication of homogeneous representatives descends with its degree. -/
instance pieceGradedMonoid : SetLike.GradedMonoid (piece 𝒜 I) where
  one_mem := by
    refine ⟨1, SetLike.GradedOne.one_mem, ?_⟩
    exact map_one (Ideal.Quotient.mkₐ k I)
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, SetLike.GradedMul.mul_mem ha hb, ?_⟩
    exact map_mul (Ideal.Quotient.mkₐ k I) a b

/-- The quotient algebra carries the induced grading, with no restriction on
negative degrees or on the grading monoid. -/
@[implicit_reducible]
def gradedAlgebra : GradedAlgebra (piece 𝒜 I) where
  toDecomposition := decomposition 𝒜 I hI
  toGradedMonoid := pieceGradedMonoid 𝒜 I

/-- Homogeneous projections commute with the quotient map. -/
@[simp]
theorem proj_mk (i : ι) (a : A) :
    letI : GradedAlgebra (piece 𝒜 I) := gradedAlgebra 𝒜 I hI
    GradedAlgebra.proj (piece 𝒜 I) i (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I (GradedAlgebra.proj 𝒜 i a) := rfl

omit [DecidableEq ι] [AddMonoid ι] [GradedAlgebra 𝒜] hI in
/-- A homogeneous representative gives a homogeneous quotient element. -/
theorem mk_mem_piece {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    Ideal.Quotient.mk I a ∈ piece 𝒜 I i := ⟨a, ha, rfl⟩

end StableCoordinate.HomogeneousQuotient

end

end OAI
end
end

section
section
namespace OAI

/-!
# The actual integer grading of the degeneration ring

The quotient `G = k[p,s,u,F,J]/(Hstar)` carries the grading with weights
`(-1,0,0,1,1)`.  This file constructs that grading, rather than assuming it,
and records the degree-zero quadric coordinates used in the Laurent picture.
It does not identify `G` with the associated graded ring of `A`.
-/

noncomputable section

namespace StableCoordinate.Obstruction

open MvPolynomial

variable (k : Type*) [CommRing k]

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The degree-`n` submodule in the actual principal quotient `G`. -/
def gPiece (n : ℤ) : Submodule k (G k) :=
  HomogeneousQuotient.piece (weightedHomogeneousSubmodule k presentationWeight) (idealG k) n

/-- Quotient homogeneity gives a genuine integer-graded algebra structure. -/
instance gGradedAlgebra : GradedAlgebra (gPiece k) :=
  HomogeneousQuotient.gradedAlgebra (weightedHomogeneousSubmodule k presentationWeight)
    (idealG k) (idealG_homogeneous k)

/-- Images of weighted-homogeneous polynomials lie in the specified quotient piece. -/
theorem mk_mem_gPiece {n : ℤ} {q : P k 5}
    (hq : q.IsWeightedHomogeneous presentationWeight n) :
    Ideal.Quotient.mk (idealG k) q ∈ gPiece k n :=
  HomogeneousQuotient.mk_mem_piece _ _ hq

/-- Each presentation generator retains its assigned (possibly negative) weight. -/
theorem gX_mem_piece (i : Fin 5) : gX k i ∈ gPiece k (presentationWeight i) :=
  mk_mem_gPiece k (isWeightedHomogeneous_X k presentationWeight i)

/-- The weight-zero invariant `x` in the degeneration ring. -/
def xG : G k := gX k 1 ^ 2 - gX k 2 ^ 2 + gX k 0 * gX k 3

/-- The weight-zero invariant `y` in the degeneration ring. -/
def yG : G k := gX k 1 + xG k * (xG k + gX k 2 ^ 2)

/-- The weight-zero invariant `z` in the degeneration ring. -/
def zG : G k := gX k 1 * xG k + gX k 0 * gX k 4

@[simp] theorem mk_xP : Ideal.Quotient.mk (idealG k) (xP k) = xG k := by
  simp [xP, xG, gX]

/-- The distinguished determinant invariant is homogeneous of degree zero. -/
theorem xG_mem_piece : xG k ∈ gPiece k 0 := by
  simpa using mk_mem_gPiece k (xP_homogeneous k)

/-- Products of two degree-zero elements again have degree zero. -/
theorem mul_mem_gPiece_zero {a b : G k} (ha : a ∈ gPiece k 0) (hb : b ∈ gPiece k 0) :
    a * b ∈ gPiece k 0 := by
  simpa using SetLike.GradedMul.mul_mem ha hb

/-- The second quadric coordinate has degree zero. -/
theorem yG_mem_piece : yG k ∈ gPiece k 0 := by
  have hs : gX k 1 ∈ gPiece k 0 := by simpa [presentationWeight] using gX_mem_piece k 1
  have hu : gX k 2 ∈ gPiece k 0 := by simpa [presentationWeight] using gX_mem_piece k 2
  have hu2 : gX k 2 ^ 2 ∈ gPiece k 0 := by
    simpa [pow_two] using mul_mem_gPiece_zero k hu hu
  exact (gPiece k 0).add_mem hs
    (mul_mem_gPiece_zero k (xG_mem_piece k) ((gPiece k 0).add_mem (xG_mem_piece k) hu2))

/-- The third quadric coordinate has degree zero. -/
theorem zG_mem_piece : zG k ∈ gPiece k 0 := by
  have hs : gX k 1 ∈ gPiece k 0 := by simpa [presentationWeight] using gX_mem_piece k 1
  have hpJ : gX k 0 * gX k 4 ∈ gPiece k 0 := by
    simpa [presentationWeight] using
      SetLike.GradedMul.mul_mem (gX_mem_piece k 0) (gX_mem_piece k 4)
  exact (gPiece k 0).add_mem (mul_mem_gPiece_zero k hs (xG_mem_piece k)) hpJ

/-- The variable `u` on the quadric is the original weight-zero generator. -/
theorem uG_mem_piece : gX k 2 ∈ gPiece k 0 := by
  simpa [presentationWeight] using gX_mem_piece k 2

/-- The defining equation of `G` in its named generators. -/
theorem g_relation :
    xG k ^ 2 * gX k 3 - (1 + 2 * gX k 1 * xG k) * gX k 4 -
      gX k 0 * gX k 4 ^ 2 = 0 := by
  simpa [Hstar, xP, xG, gX, map_ofNat] using mk_Hstar k

/-- The quadric equation follows from the actual defining relation of `G`. -/
theorem g_quadric_relation : xG k * yG k - zG k * (zG k + 1) = 0 := by
  calc
    xG k * yG k - zG k * (zG k + 1) =
      gX k 0 * (xG k ^ 2 * gX k 3 -
        (1 + 2 * gX k 1 * xG k) * gX k 4 - gX k 0 * gX k 4 ^ 2) := by
      unfold yG zG xG
      ring
    _ = 0 := by rw [g_relation k, mul_zero]


/-- Polynomial map implementing the quadric coordinates in `G`. -/
def baseToDegenerationPre : P k 4 →ₐ[k] G k :=
  MvPolynomial.aeval ![xG k, yG k, zG k, gX k 2]

/-- The quadric relation vanishes under the polynomial substitution. -/
theorem baseToDegenerationPre_relation :
    baseToDegenerationPre k (quadricRelation k) = 0 := by
  simpa [baseToDegenerationPre, quadricRelation] using g_quadric_relation k

/-- The canonical algebra homomorphism from the quadric ring into `G`. -/
def baseToDegeneration : B k →ₐ[k] G k :=
  Ideal.Quotient.liftₐ (idealB k) (baseToDegenerationPre k) (by
    intro q hq
    change q ∈ Ideal.span ({quadricRelation k} : Set (P k 4)) at hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    simp [map_mul, baseToDegenerationPre_relation])

@[simp] theorem baseToDegeneration_mk (q : P k 4) :
    baseToDegeneration k (Ideal.Quotient.mk (idealB k) q) =
      baseToDegenerationPre k q := rfl

@[simp] theorem baseToDegeneration_bX (i : Fin 4) :
    baseToDegeneration k (bX k i) = ![xG k, yG k, zG k, gX k 2] i := by
  simp [bX, baseToDegeneration_mk, baseToDegenerationPre]

/-- All four polynomial substitution values lie in degree zero. -/
theorem baseToDegenerationPre_X_mem_piece (i : Fin 4) :
    baseToDegenerationPre k (X i) ∈ gPiece k 0 := by
  simp only [baseToDegenerationPre, aeval_X]
  fin_cases i
  · exact xG_mem_piece k
  · exact yG_mem_piece k
  · exact zG_mem_piece k
  · exact uG_mem_piece k

/-- The complete quadric coordinate ring lands in weight zero. -/
theorem baseToDegeneration_mem_piece (q : B k) :
    baseToDegeneration k q ∈ gPiece k 0 := by
  refine Quotient.inductionOn' q ?_
  intro p
  change baseToDegenerationPre k p ∈ gPiece k 0
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [baseToDegenerationPre, aeval_C]
      rw [← (Ideal.Quotient.mkₐ k (idealG k)).commutes r]
      exact mk_mem_gPiece k (isWeightedHomogeneous_C presentationWeight r)
  | add p q hp hq =>
      rw [map_add]
      exact (gPiece k 0).add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem_gPiece_zero k hp (baseToDegenerationPre_X_mem_piece k i)


@[simp] theorem baseToDegeneration_sB :
    baseToDegeneration k (sB k) = gX k 1 := by
  simp only [sB, map_sub, map_mul, map_add, map_pow, baseToDegeneration_bX]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
    yG]
  ring

@[simp] theorem baseToDegeneration_f0 :
    baseToDegeneration k (f0 k) = gX k 0 * gX k 3 := by
  simp only [f0, map_sub, map_add, map_pow, baseToDegeneration_bX, baseToDegeneration_sB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, xG]
  ring

@[simp] theorem baseToDegeneration_g0 :
    baseToDegeneration k (g0 k) = gX k 0 * gX k 4 := by
  simp only [g0, map_sub, map_mul, baseToDegeneration_bX, baseToDegeneration_sB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, zG]
  ring

end StableCoordinate.Obstruction

end

end OAI
end
end

section
section
namespace OAI

/-!
# A shifted derivation on the extended Rees algebra

A derivation with filtration shift `m` acts coefficientwise on Laurent
polynomials and is multiplied by `T^m`.  It preserves the Rees algebra,
annihilates its parameter, and hence descends to the associated graded ring.
-/

namespace StableCoordinate.FilteredRees

open AddMonoidAlgebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Coefficientwise application of a linear map to Laurent polynomials. -/
noncomputable def coefficientLinear (f : A →ₗ[k] A) :
    LaurentPolynomial A →ₗ[k] LaurentPolynomial A :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap f).comp
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)

@[simp] theorem coefficientLinear_coeff (f : A →ₗ[k] A)
    (p : LaurentPolynomial A) (d : ℤ) :
    (coefficientLinear f p).coeff d = f (p.coeff d) := rfl

@[simp] theorem coefficientLinear_single (f : A →ₗ[k] A) (d : ℤ) (a : A) :
    coefficientLinear f (single d a) = single d (f a) := by
  ext i
  rw [coefficientLinear_coeff]
  simp only [coeff_single, Finsupp.single_apply]
  split_ifs <;> simp only [map_zero]

private theorem coefficientLinear_leibniz (D : Derivation k A A)
    (p q : LaurentPolynomial A) :
    coefficientLinear D.toLinearMap (p * q) =
      p * coefficientLinear D.toLinearMap q + q * coefficientLinear D.toLinearMap p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, map_zero, mul_zero, add_zero]
  | add p₁ p₂ ih₁ ih₂ =>
      simp only [add_mul, map_add, ih₁, ih₂, mul_add]
      abel
  | single i a =>
      induction q using AddMonoidAlgebra.induction_linear with
      | zero => simp only [zero_mul, map_zero, mul_zero, add_zero]
      | add q₁ q₂ ih₁ ih₂ =>
          simp only [mul_add, map_add, ih₁, ih₂, add_mul]
          abel
      | single j b =>
          simp only [single_mul_single, coefficientLinear_single]
          change single (i + j) (D (a * b)) =
            single (i + j) (a * D b) + single (j + i) (b * D a)
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, single_add]
          rw [add_comm j i]

/-- Coefficientwise extension of a derivation, fixing the Laurent parameter. -/
noncomputable def coefficientDerivation (D : Derivation k A A) :
    Derivation k (LaurentPolynomial A) (LaurentPolynomial A) :=
  Derivation.mk' (coefficientLinear D.toLinearMap) (by
    intro p q
    exact coefficientLinear_leibniz D p q)

@[simp] theorem coefficientDerivation_coeff (D : Derivation k A A)
    (p : LaurentPolynomial A) (d : ℤ) :
    (coefficientDerivation D p).coeff d = D (p.coeff d) := rfl

@[simp] theorem coefficientDerivation_single (D : Derivation k A A)
    (d : ℤ) (a : A) :
    coefficientDerivation D (single d a) = single d (D a) :=
  coefficientLinear_single D.toLinearMap d a

/-- Multiplication by a Laurent monomial changes the filtration shift. -/
noncomputable def shiftedDerivation (D : Derivation k A A) (m : ℤ) :
    Derivation k (LaurentPolynomial A) (LaurentPolynomial A) :=
  (single m (1 : A) : LaurentPolynomial A) • coefficientDerivation D

@[simp] theorem shiftedDerivation_coeff (D : Derivation k A A) (m : ℤ)
    (p : LaurentPolynomial A) (d : ℤ) :
    (shiftedDerivation D m p).coeff d = D (p.coeff (d - m)) := by
  change (single m 1 * coefficientDerivation D p).coeff d = _
  rw [coeff_single_mul_apply, one_mul, coefficientDerivation_coeff]
  congr 2
  omega

@[simp] theorem shiftedDerivation_single (D : Derivation k A A) (m d : ℤ) (a : A) :
    shiftedDerivation D m (single d a) = single (d + m) (D a) := by
  change single m 1 * coefficientDerivation D (single d a) = _
  rw [coefficientDerivation_single, single_mul_single, one_mul, add_comm]


/-- Iterating the shifted Laurent derivation on a monomial does not introduce
any additional coefficient factors. -/
theorem shiftedDerivation_iterate_single (D : Derivation k A A)
    (m d : ℤ) (a : A) (n : ℕ) :
    ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n])
      (single d a) = single (d + (n : ℤ) * m) (((D : A → A)^[n]) a) := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, shiftedDerivation_single,
        Function.iterate_succ_apply']
      congr 1
      push_cast
      ring

/-- Local nilpotence extends to Laurent polynomials after any integer shift. -/
theorem shiftedDerivation_locallyNilpotent (D : Derivation k A A) (m : ℤ)
    (hD : ∀ a, ∃ n, ((D : A → A)^[n]) a = 0) :
    ∀ p : LaurentPolynomial A,
      ∃ n, ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n]) p = 0 := by
  intro p
  have hzero : ∀ n, ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n]) 0 = 0 :=
    fun n => Function.iterate_fixed (map_zero (shiftedDerivation D m)) n
  have hadd : ∀ n (p q : LaurentPolynomial A),
      ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n]) (p + q) =
      ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n]) p +
      ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n]) q := by
    intro n p q
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, rfl⟩
  | add p q hp hq =>
      obtain ⟨n, hn⟩ := hp
      obtain ⟨l, hl⟩ := hq
      refine ⟨n + l, ?_⟩
      rw [hadd]
      have hpn : ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n+l]) p = 0 := by
        rw [Nat.add_comm, Function.iterate_add_apply, hn, hzero]
      have hql : ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n+l]) q = 0 := by
        rw [Function.iterate_add_apply, hl, hzero]
      rw [hpn, hql, add_zero]
  | single d a =>
      obtain ⟨n, hn⟩ := hD a
      exact ⟨n, by rw [shiftedDerivation_iterate_single, hn, single_zero]⟩

variable (F : ℤ → Submodule k A) [SetLike.GradedMonoid F]
variable (D : Derivation k A A) (m : ℤ)
variable (hshift : ∀ d (a : A), a ∈ F d → D a ∈ F (d + m))

/-- Restriction of the shifted Laurent derivation to the Rees algebra. -/
noncomputable def reesDerivation : Derivation k (rees F) (rees F) where
  toFun p := ⟨shiftedDerivation D m p, by
    intro d
    rw [shiftedDerivation_coeff]
    simpa only [sub_add_cancel] using hshift (d - m) ((p : LaurentPolynomial A).coeff (d - m))
      (p.property (d - m))⟩
  map_add' p q := Subtype.ext ((shiftedDerivation D m).map_add p q)
  map_smul' c p := Subtype.ext ((shiftedDerivation D m).map_smul c p)
  map_one_eq_zero' := Subtype.ext (shiftedDerivation D m).map_one_eq_zero
  leibniz' p q := Subtype.ext ((shiftedDerivation D m).leibniz p q)

@[simp] theorem reesDerivation_coe (p : rees F) :
    (reesDerivation F D m hshift p : LaurentPolynomial A) = shiftedDerivation D m p := rfl

@[simp] theorem reesDerivation_parameter (hmono : Monotone F) :
    reesDerivation F D m hshift (parameter F hmono) = 0 := by
  apply Subtype.ext
  change shiftedDerivation D m (single 1 1) = 0
  rw [shiftedDerivation_single, Derivation.map_one_eq_zero, single_zero]

/-- The parameter ideal is invariant under the Rees derivation. -/
theorem reesDerivation_preserves_parameterIdeal (hmono : Monotone F)
    (p : rees F) (hp : p ∈ parameterIdeal F hmono) :
    reesDerivation F D m hshift p ∈ parameterIdeal F hmono := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [Derivation.leibniz, reesDerivation_parameter, smul_zero, add_zero]
  exact Ideal.mem_span_singleton.mpr ⟨reesDerivation F D m hshift q, rfl⟩

/-- The induced derivation on the genuine associated graded ring. -/
noncomputable def gradedDerivation (hmono : Monotone F) :
    Derivation k (Gr F hmono) (Gr F hmono) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective k (parameterIdeal F hmono))
    (d := reesDerivation F D m hshift) (by
      intro p hp
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact reesDerivation_preserves_parameterIdeal F D m hshift hmono p
        (Ideal.Quotient.eq_zero_iff_mem.mp hp))


@[simp] theorem gradedDerivation_mk (hmono : Monotone F) (p : rees F) :
    gradedDerivation F D m hshift hmono (Ideal.Quotient.mk (parameterIdeal F hmono) p) =
      Ideal.Quotient.mk (parameterIdeal F hmono) (reesDerivation F D m hshift p) :=
  Derivation.liftOfSurjective_apply _ _ p

/-- Exact representative formula for the induced homogeneous derivation. -/
theorem gradedDerivation_initial (hmono : Monotone F) (d : ℤ) (a : F d) :
    gradedDerivation F D m hshift hmono (initial F hmono d a) =
      initial F hmono (d + m) ⟨D a, hshift d a a.property⟩ := by
  rw [initial, gradedDerivation_mk]
  congr 1
  apply Subtype.ext
  exact shiftedDerivation_single D m d a

theorem reesDerivation_iterate_coe (p : rees F) (n : ℕ) :
    (((reesDerivation F D m hshift : rees F → rees F)^[n]) p : LaurentPolynomial A) =
      ((shiftedDerivation D m : LaurentPolynomial A → LaurentPolynomial A)^[n]) p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', reesDerivation_coe, ih,
        Function.iterate_succ_apply']

theorem reesDerivation_locallyNilpotent
    (hD : ∀ a, ∃ n, ((D : A → A)^[n]) a = 0) :
    ∀ p : rees F, ∃ n, ((reesDerivation F D m hshift : rees F → rees F)^[n]) p = 0 := by
  intro p
  obtain ⟨n, hn⟩ := shiftedDerivation_locallyNilpotent D m hD (p : LaurentPolynomial A)
  refine ⟨n, Subtype.ext ?_⟩
  rw [reesDerivation_iterate_coe]
  exact hn

theorem gradedDerivation_iterate_mk (hmono : Monotone F) (p : rees F) (n : ℕ) :
    ((gradedDerivation F D m hshift hmono : Gr F hmono → Gr F hmono)^[n])
      (Ideal.Quotient.mk (parameterIdeal F hmono) p) =
    Ideal.Quotient.mk (parameterIdeal F hmono)
      (((reesDerivation F D m hshift : rees F → rees F)^[n]) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, gradedDerivation_mk,
        Function.iterate_succ_apply']

/-- Local nilpotence passes to the actual associated graded ring. -/
theorem gradedDerivation_locallyNilpotent (hmono : Monotone F)
    (hD : ∀ a, ∃ n, ((D : A → A)^[n]) a = 0) :
    ∀ p : Gr F hmono,
      ∃ n, ((gradedDerivation F D m hshift hmono : Gr F hmono → Gr F hmono)^[n]) p = 0 := by
  intro p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨n, hn⟩ := reesDerivation_locallyNilpotent F D m hshift hD q
  exact ⟨n, by rw [gradedDerivation_iterate_mk, hn, map_zero]⟩

/-- Attaining the filtration shift on one element forces a nonzero leading
associated-graded derivation. -/
theorem gradedDerivation_ne_zero (hmono : Monotone F) (d : ℤ) (a : F d)
    (hDa : D a ∉ F (d + m - 1)) :
    gradedDerivation F D m hshift hmono ≠ 0 := by
  intro hzero
  have hz := congrArg (fun E : Derivation k (Gr F hmono) (Gr F hmono) =>
    E (initial F hmono d a)) hzero
  rw [gradedDerivation_initial, Derivation.zero_apply] at hz
  exact hDa ((initial_eq_zero_iff F hmono (d + m) _).mp hz)

/-- Every invariant representative gives an invariant initial form. -/
theorem gradedDerivation_initial_eq_zero (hmono : Monotone F) (d : ℤ) (a : F d)
    (ha : D a = 0) :
    gradedDerivation F D m hshift hmono (initial F hmono d a) = 0 := by
  rw [gradedDerivation_initial, initial_eq_zero_iff]
  change D a ∈ F (d + m - 1)
  rw [ha]
  exact (F (d + m - 1)).zero_mem

end StableCoordinate.FilteredRees

end OAI
end
end

section
section
namespace OAI

/-!
# Integer filtration degree and initial forms

Section 3 uses an exhaustive separated increasing filtration indexed by all
integers, including negative integers.  These generic lemmas prove that every
nonzero element has a least layer and that its image modulo the preceding layer
is nonzero.  They do not assume any coordinate obstruction or associated-graded
presentation.
-/

namespace StableCoordinate
namespace IntegerFiltration

/-- The integer degree is the infimum of the layers containing an element.
The lemmas below show that for a nonzero element this infimum is attained. -/
noncomputable def degree {A : Type*} (F : ℤ → Set A) (x : A) : ℤ :=
  sInf {d : ℤ | x ∈ F d}

/-- A least layer computes the filtration degree. -/
theorem degree_eq_of_least {A : Type*} (F : ℤ → Set A) {x : A} {d : ℤ}
    (hd : x ∈ F d) (hleast : ∀ e : ℤ, x ∈ F e → d ≤ e) :
    degree F x = d := by
  exact IsLeast.csInf_eq ⟨hd, hleast⟩

section LeastDegree

variable {A : Type*} [Zero A]

/-- An exhaustive separated increasing integer filtration gives every nonzero
object a genuine least degree, not merely an infimum or a natural-number degree. -/
theorem exists_least_index (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) :
    ∃ d : ℤ, x ∈ F d ∧ ∀ e : ℤ, x ∈ F e → d ≤ e := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℤ, x ∉ F b := by
    by_contra habs
    push Not at habs
    exact hx (hseparated x habs)
  apply Int.exists_least_of_bdd _ (hexhaustive x)
  refine ⟨b + 1, fun e he => ?_⟩
  have hnot : ¬ e ≤ b := fun heb => hb (hmono heb he)
  omega

/-- In particular the initial form of a nonzero element is represented in one
layer but not the preceding layer. -/
theorem exists_initial_index (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) :
    ∃ d : ℤ, x ∈ F d ∧ x ∉ F (d - 1) := by
  obtain ⟨d, hd, hleast⟩ := exists_least_index F hmono hexhaustive hseparated hx
  refine ⟨d, hd, fun hprev => ?_⟩
  have := hleast (d - 1) hprev
  omega

/-- The degree of a nonzero element is an attained least index. -/
theorem degree_spec (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) :
    x ∈ F (degree F x) ∧ ∀ e : ℤ, x ∈ F e → degree F x ≤ e := by
  obtain ⟨d, hd, hleast⟩ := exists_least_index F hmono hexhaustive hseparated hx
  rw [degree_eq_of_least F hd hleast]
  exact ⟨hd, hleast⟩

/-- The preceding layer misses every nonzero element. -/
theorem not_mem_degree_sub_one (F : ℤ → Set A) (hmono : Monotone F)
    (hexhaustive : ∀ x : A, ∃ d : ℤ, x ∈ F d)
    (hseparated : ∀ x : A, (∀ d : ℤ, x ∈ F d) → x = 0)
    {x : A} (hx : x ≠ 0) : x ∉ F (degree F x - 1) := by
  intro h
  have := (degree_spec F hmono hexhaustive hseparated hx).2 _ h
  omega

end LeastDegree

section InitialForm

variable {K A : Type*} [Ring K] [AddCommGroup A] [Module K A]

/-- Separation phrased as a lattice intersection implies elementwise separation. -/
theorem separated_of_iInf_eq_bot (F : ℤ → Submodule K A) (hF : ⨅ d, F d = ⊥)
    (x : A) (hx : ∀ d : ℤ, x ∈ F d) : x = 0 := by
  have hx' : x ∈ ⨅ d, F d := (Submodule.mem_iInf F).mpr hx
  rw [hF] at hx'
  exact hx'

end InitialForm

end IntegerFiltration
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Bounded derivation shifts for the integer source filtration

This proves the generator-bound step in equation `gr:shift` of the source.
It uses the actual five-variable integer filtration, including negative
indices.  Bounds on derivatives of the five generators imply one common
bound on the derivative of every filtration piece.
-/

namespace StableCoordinate
namespace Filtration

open MvPolynomial

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- The image of each monomial lies in its assigned integer filtration layer. -/
theorem image_monomial_mem (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
    (s : Fin 5 →₀ ℕ) (c : K) :
    φ (monomial s c) ∈ imagePiece φ (monomialWeight s) :=
  ⟨monomial s c, monomial_mem_piece K le_rfl c, rfl⟩

/-- The weight of a pure power is its exponent times the variable weight. -/
theorem monomialWeight_single (i : Fin 5) (n : ℕ) :
    monomialWeight (Finsupp.single i n) =
      n • monomialWeight (Finsupp.single i 1) := by
  fin_cases i <;> simp [monomialWeight]

/-- The product rule propagates a common filtration shift through multiplication. -/
theorem derivation_mul_mem_imagePiece
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (D : Derivation K A A)
    {a b : A} {d e m : ℤ}
    (ha : a ∈ imagePiece φ d) (hb : b ∈ imagePiece φ e)
    (hDa : D a ∈ imagePiece φ (d + m))
    (hDb : D b ∈ imagePiece φ (e + m)) :
    D (a * b) ∈ imagePiece φ (d + e + m) := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  apply (imagePiece φ _).add_mem
  · simpa only [add_assoc] using mul_mem_imagePiece φ ha hDb
  · convert mul_mem_imagePiece φ hb hDa using 1
    all_goals try with_reducible_and_instances rfl
    congr 1
    omega

/-- The product rule propagates a common filtration shift through every power. -/
theorem derivation_pow_mem_imagePiece
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (D : Derivation K A A)
    {a : A} {d m : ℤ}
    (ha : a ∈ imagePiece φ d) (hDa : D a ∈ imagePiece φ (d + m))
    (n : ℕ) : D (a ^ n) ∈ imagePiece φ (n • d + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    convert derivation_mul_mem_imagePiece φ D (SetLike.pow_mem_graded n ha) ha ih hDa using 1
    all_goals try with_reducible_and_instances rfl
    congr 1
    simp only [succ_nsmul]

/-- A bound on generator derivatives gives the exact monomial-weight bound. -/
theorem derivation_monomial_mem_imagePiece
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (D : Derivation K A A) (m : ℤ)
    (hD : ∀ i : Fin 5, D (φ (X i)) ∈
      imagePiece φ (monomialWeight (Finsupp.single i 1) + m))
    (s : Fin 5 →₀ ℕ) (c : K) :
    D (φ (monomial s c)) ∈ imagePiece φ (monomialWeight s + m) := by
  have hone : ∀ s : Fin 5 →₀ ℕ,
      D (φ (monomial s 1)) ∈ imagePiece φ (monomialWeight s + m) := by
    intro s
    induction s using Finsupp.induction with
    | zero => simp
    | single_add i n s hni hn ih =>
      rw [add_comm (Finsupp.single i n), monomial_add_single, map_mul]
      have hpow := derivation_pow_mem_imagePiece φ D
        (image_monomial_mem φ (Finsupp.single i 1) 1) (hD i) n
      change D (φ (X i) ^ n) ∈ _ at hpow
      have hmul := derivation_mul_mem_imagePiece φ D
        (image_monomial_mem φ s 1)
        (SetLike.pow_mem_graded n (image_monomial_mem φ (Finsupp.single i 1) 1))
        ih hpow
      rw [map_add, monomialWeight_single i n]
      simpa only [map_pow, MvPolynomial.X] using hmul
  have hsmul := (imagePiece φ _).smul_mem c (hone s)
  have hmono : monomial s c = c • (monomial s 1 : MvPolynomial (Fin 5) K) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  rw [hmono, map_smul, Derivation.map_smul]
  exact hsmul

/-- Generator bounds extend to every element of a source filtration piece. -/
theorem derivation_source_piece_mem_imagePiece
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (D : Derivation K A A) (m : ℤ)
    (hD : ∀ i : Fin 5, D (φ (X i)) ∈
      imagePiece φ (monomialWeight (Finsupp.single i 1) + m))
    {q : MvPolynomial (Fin 5) K} {d : ℤ} (hq : q ∈ piece K d) :
    D (φ q) ∈ imagePiece φ (d + m) := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨s, hs, rfl⟩ := hq
    have hsm : monomialWeight s + m ≤ d + m := by omega
    exact imagePiece_mono φ hsm
      (derivation_monomial_mem_imagePiece φ D m hD s 1)
  | zero => simp
  | add q r hq hr ihq ihr =>
    simpa only [map_add] using (imagePiece φ _).add_mem ihq ihr
  | smul c q hq ihq =>
    simpa only [map_smul, Derivation.map_smul] using (imagePiece φ _).smul_mem c ihq

/-- The source's bounded-shift assertion, for every integer filtration degree. -/
theorem derivation_imagePiece_le
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (D : Derivation K A A) (m : ℤ)
    (hD : ∀ i : Fin 5, D (φ (X i)) ∈
      imagePiece φ (monomialWeight (Finsupp.single i 1) + m))
    (d : ℤ) :
    imagePiece φ d ≤ (imagePiece φ (d + m)).comap D.toLinearMap := by
  rintro a ⟨q, hq, rfl⟩
  exact derivation_source_piece_mem_imagePiece φ D m hD hq

/-- A derivation vanishing on all presentation generators is zero. -/
theorem derivation_eq_zero_of_generator_values
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hφ : Function.Surjective φ)
    (D : Derivation K A A) (hD : ∀ i : Fin 5, D (φ (X i)) = 0) : D = 0 := by
  ext a
  obtain ⟨q, rfl⟩ := hφ a
  change D (φ q) = 0
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r ihq ihr => simp [ihq, ihr]
  | mul_X q i ihq => simp [D.leibniz, ihq, hD]

/-- A nonzero derivation has a nonzero value on a presentation generator. -/
theorem exists_ne_zero_generator_value
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hφ : Function.Surjective φ)
    (D : Derivation K A A) (hD : D ≠ 0) :
    ∃ i : Fin 5, D (φ (X i)) ≠ 0 := by
  by_contra h
  push Not at h
  exact hD (derivation_eq_zero_of_generator_values φ hφ D h)

/-- Separation makes the maximal generator shift sharp.  Some nonzero
generator image lands in degree `weight + m`, but not the preceding layer.
This is exactly the nonvanishing criterion for the source's leading derivation. -/
theorem exists_attained_derivation_imagePiece_shift
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hφ : Function.Surjective φ)
    (hsep : (⨅ d : ℤ, imagePiece φ d) = ⊥)
    (D : Derivation K A A) (hD : D ≠ 0) :
    ∃ (m : ℤ) (i : Fin 5),
      D (φ (X i)) ≠ 0 ∧
      D (φ (X i)) ∈ imagePiece φ (monomialWeight (Finsupp.single i 1) + m) ∧
      D (φ (X i)) ∉ imagePiece φ (monomialWeight (Finsupp.single i 1) + m - 1) ∧
      ∀ d : ℤ, imagePiece φ d ≤ (imagePiece φ (d + m)).comap D.toLinearMap := by
  classical
  let F : ℤ → Set A := fun d => (imagePiece φ d : Set A)
  have hmono : Monotone F := fun _ _ h => imagePiece_mono φ h
  have hext : ∀ a : A, ∃ d : ℤ, a ∈ F d := exists_mem_imagePiece φ hφ
  have hseparated : ∀ a : A, (∀ d : ℤ, a ∈ F d) → a = 0 :=
    IntegerFiltration.separated_of_iInf_eq_bot (imagePiece φ) hsep
  let deg : Fin 5 → ℤ := fun i => IntegerFiltration.degree F (D (φ (X i)))
  let S : Finset (Fin 5) := Finset.univ.filter fun i => D (φ (X i)) ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_ne_zero_generator_value φ hφ D hD
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image S
    (fun i : Fin 5 => deg i - monomialWeight (Finsupp.single i 1)) hS
  have hiD : D (φ (X i)) ≠ 0 := (Finset.mem_filter.mp hi).2
  let m : ℤ := deg i - monomialWeight (Finsupp.single i 1)
  have him : monomialWeight (Finsupp.single i 1) + m = deg i := by
    dsimp [m]
    omega
  have hbounded : ∀ j : Fin 5, D (φ (X j)) ∈
      imagePiece φ (monomialWeight (Finsupp.single j 1) + m) := by
    intro j
    by_cases hjD : D (φ (X j)) = 0
    · rw [hjD]
      exact (imagePiece φ _).zero_mem
    · have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjD⟩
      have hmax := himax j hj
      have hdeg := (IntegerFiltration.degree_spec F hmono hext hseparated hjD).1
      apply imagePiece_mono φ _ hdeg
      change deg j ≤ monomialWeight (Finsupp.single j 1) +
        (deg i - monomialWeight (Finsupp.single i 1))
      omega
  refine ⟨m, i, hiD, hbounded i, ?_, derivation_imagePiece_le φ D m hbounded⟩
  rw [him]
  exact IntegerFiltration.not_mem_degree_sub_one F hmono hext hseparated hiD

end Filtration
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Derivations obtained from polynomial coordinate systems

The first step of §3 of the manuscript chooses a partial derivative in a
coordinate distinct from the distinguished coordinate and a positive-degree
invariant.  This file supplies the algebraic part of that choice: partial
derivatives of multivariate polynomials are locally nilpotent, and this
property, nonvanishing, and the values on coordinates transport through an
actual algebra equivalence.
-/

noncomputable section

namespace StableCoordinate.CoordinateDerivation

open MvPolynomial

section Partial

variable {k σ : Type*} [CommSemiring k]

/-- A coefficient vanishes once the number of differentiations exceeds the
available exponent in the chosen variable. -/
theorem coeff_iterate_pderiv_eq_zero (i : σ) (p : MvPolynomial σ k)
    (n : ℕ) (m : σ →₀ ℕ) (h : p.degreeOf i < m i + n) :
    (((pderiv i : Derivation k (MvPolynomial σ k)
      (MvPolynomial σ k)) : MvPolynomial σ k → MvPolynomial σ k)^[n] p).coeff m = 0 := by
  classical
  induction n generalizing m with
  | zero =>
      simp only [Nat.add_zero] at *
      by_contra hn
      exact (not_lt_of_ge (monomial_le_degreeOf i (mem_support_iff.mpr hn))) h
  | succ n ih =>
      rw [Function.iterate_succ_apply', coeff_pderiv]
      have hm : p.degreeOf i < (m + Finsupp.single i 1 : σ →₀ ℕ) i + n := by
        simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
          (show p.degreeOf i < m i + 1 + n by omega)
      rw [ih _ hm, zero_mul]

/-- Multivariate partial derivatives are pointwise locally nilpotent, over an
arbitrary commutative coefficient semiring. -/
theorem pderiv_locallyNilpotent (i : σ) (p : MvPolynomial σ k) :
    ∃ n : ℕ, (((pderiv i : Derivation k (MvPolynomial σ k)
      (MvPolynomial σ k)) : MvPolynomial σ k → MvPolynomial σ k)^[n]) p = 0 := by
  refine ⟨p.degreeOf i + 1, ?_⟩
  ext m
  simp only [MvPolynomial.coeff_zero]
  apply coeff_iterate_pderiv_eq_zero
  omega

end Partial

section Transport

variable {k A B : Type*} [CommSemiring k] [CommSemiring A] [CommSemiring B]
  [Algebra k A] [Algebra k B]

/-- Transport of a derivation through an algebra equivalence. -/
def transport (e : A ≃ₐ[k] B) (D : Derivation k A A) : Derivation k B B where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
      AlgEquiv.apply_symm_apply]

@[simp] theorem transport_apply (e : A ≃ₐ[k] B) (D : Derivation k A A) (b : B) :
    transport e D b = e (D (e.symm b)) := rfl

/-- Iterating a transported derivation is conjugate to iterating the original
one.  In particular, no fixed bound on the nilpotence index is assumed. -/
theorem transport_iterate (e : A ≃ₐ[k] B) (D : Derivation k A A) (n : ℕ) (b : B) :
    ((transport e D : B → B)^[n]) b = e (((D : A → A)^[n]) (e.symm b)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- Pointwise local nilpotence is invariant under an algebra equivalence. -/
theorem transport_locallyNilpotent (e : A ≃ₐ[k] B) (D : Derivation k A A)
    (hD : ∀ a, ∃ n : ℕ, ((D : A → A)^[n]) a = 0) :
    ∀ b, ∃ n : ℕ, ((transport e D : B → B)^[n]) b = 0 := by
  intro b
  obtain ⟨n, hn⟩ := hD (e.symm b)
  exact ⟨n, by rw [transport_iterate, hn, map_zero]⟩

@[simp] theorem transport_apply_image (e : A ≃ₐ[k] B) (D : Derivation k A A) (a : A) :
    transport e D (e a) = e (D a) := by simp

/-- Transport does not turn a nonzero derivation into zero. -/
theorem transport_ne_zero (e : A ≃ₐ[k] B) (D : Derivation k A A) (hD : D ≠ 0) :
    transport e D ≠ 0 := by
  intro h
  apply hD
  ext a
  have ha := congrArg (fun E : Derivation k B B => E (e a)) h
  simpa using e.injective (by simpa using ha)

end Transport

section Coordinates

variable {k σ A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- Partial differentiation in a specified member of a polynomial coordinate
system, expressed intrinsically on the target algebra. -/
def coordinatePartial (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) : Derivation k A A :=
  transport e (pderiv i)

@[simp] theorem coordinatePartial_self (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) :
    coordinatePartial e i (e (X i)) = 1 := by
  simp [coordinatePartial]

@[simp] theorem coordinatePartial_other (e : MvPolynomial σ k ≃ₐ[k] A)
    {i j : σ} (h : j ≠ i) : coordinatePartial e i (e (X j)) = 0 := by
  simp [coordinatePartial, pderiv_X_of_ne h]

theorem coordinatePartial_locallyNilpotent (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) :
    ∀ a, ∃ n : ℕ, ((coordinatePartial e i : A → A)^[n]) a = 0 :=
  transport_locallyNilpotent e (pderiv i) (pderiv_locallyNilpotent i)

theorem coordinatePartial_ne_zero [Nontrivial A]
    (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) : coordinatePartial e i ≠ 0 := by
  intro h
  have hi := congrArg (fun D : Derivation k A A => D (e (X i))) h
  simp at hi

/-- A proper subalgebra cannot contain every member of a polynomial coordinate
system.  For the manuscript this subalgebra is the degree-at-most-zero part of
the multiplicative integer filtration. -/
theorem exists_coordinate_not_mem (e : MvPolynomial σ k ≃ₐ[k] A)
    (S : Subalgebra k A) (hS : S ≠ ⊤) : ∃ j, e (X j) ∉ S := by
  classical
  by_contra h
  have hX : ∀ j, e (X j) ∈ S := by simpa only [not_exists, not_not] using h
  apply hS
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨p, rfl⟩ := e.surjective a
  induction p using MvPolynomial.induction_on with
  | C r =>
      change e (algebraMap k (MvPolynomial σ k) r) ∈ S
      rw [e.commutes]
      exact S.algebraMap_mem r
  | add p q hp hq => simpa using S.add_mem hp hq
  | mul_X p j hp => simpa using S.mul_mem hp (hX j)

/-- The exact algebraic choice at the start of the coordinate obstruction:
if the distinguished coordinate lies in a proper subalgebra of a polynomial
ring of dimension at least three, a nonzero locally nilpotent derivation
kills both that coordinate and a coordinate outside the subalgebra. -/
theorem exists_lnd_invariant_outside [Nontrivial A] {n : ℕ} (hn : 2 < n)
    (e : MvPolynomial (Fin n) k ≃ₐ[k] A) (S : Subalgebra k A)
    (hS : S ≠ ⊤) (i : Fin n) (hi : e (X i) ∈ S) :
    ∃ D : Derivation k A A, D ≠ 0 ∧
      (∀ a, ∃ r : ℕ, ((D : A → A)^[r]) a = 0) ∧
      D (e (X i)) = 0 ∧ ∃ j : Fin n, j ≠ i ∧ e (X j) ∉ S ∧ D (e (X j)) = 0 := by
  obtain ⟨j, hj⟩ := exists_coordinate_not_mem e S hS
  have hji : j ≠ i := by
    intro h
    apply hj
    simpa [h] using hi
  obtain ⟨l, hli, hlj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
  refine ⟨coordinatePartial e l, coordinatePartial_ne_zero e l,
    coordinatePartial_locallyNilpotent e l, coordinatePartial_other e hli.symm,
    j, hji, hj, coordinatePartial_other e hlj.symm⟩

end Coordinates

end StableCoordinate.CoordinateDerivation

end

end OAI
end
end

section
section
namespace OAI

/-!
# A coordinate system produces a leading locally nilpotent derivation

This is the first half of the source's coordinate obstruction, through the
construction of a nonzero homogeneous locally nilpotent derivation on the
actual associated graded ring.  Its distinguished invariant has negative
degree; its second invariant has strictly positive degree and is nonzero.
The derivation and its shift are constructed, not postulated.
-/

namespace StableCoordinate.FilteredRees

open MvPolynomial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The degree-at-most-zero part of a multiplicative integer filtration is a
subalgebra. -/
def degreeZeroSubalgebra (F : ℤ → Submodule k A) [SetLike.GradedMonoid F] :
    Subalgebra k A where
  carrier := F 0
  zero_mem' := (F 0).zero_mem
  one_mem' := SetLike.one_mem_graded F
  add_mem' := (F 0).add_mem
  mul_mem' ha hb := by
    change _ ∈ F 0
    exact SetLike.mul_mem_graded ha hb
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (F 0).smul_mem r (SetLike.one_mem_graded F)

@[simp] theorem mem_degreeZeroSubalgebra
    (F : ℤ → Submodule k A) [SetLike.GradedMonoid F] (a : A) :
    a ∈ degreeZeroSubalgebra F ↔ a ∈ F 0 := Iff.rfl

/-- A nonzero positive-degree initial form witnesses that the degree-zero
subalgebra is proper.  This lets a presentation of the graded ring supply the
properness input without a separate argument about coordinates. -/
theorem degreeZeroSubalgebra_ne_top_of_initial_ne_zero
    (F : ℤ → Submodule k A) [SetLike.GradedMonoid F] (hmono : Monotone F)
    {d : ℤ} (hd : 0 < d) (a : F d)
    (ha : initial F hmono d a ≠ 0) : degreeZeroSubalgebra F ≠ ⊤ := by
  intro htop
  have ha0 : (a : A) ∈ F 0 := by
    change (a : A) ∈ degreeZeroSubalgebra F
    rw [htop]
    trivial
  exact ha ((initial_eq_zero_iff F hmono d a).mpr
    (hmono (by omega : 0 ≤ d - 1) ha0))

/-- A nonzero locally nilpotent derivation on a separated five-generator
presentation has an actual nonzero homogeneous leading derivation.  All
invariant initial forms remain invariant. -/
theorem exists_leading_lnd
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (hφ : Function.Surjective φ)
    (hsep : (⨅ d : ℤ, Filtration.imagePiece φ d) = ⊥)
    (D : Derivation k A A) (hD : D ≠ 0)
    (hln : ∀ a, ∃ n : ℕ, ((D : A → A)^[n]) a = 0) :
    ∃ (m : ℤ) (δ : Derivation k
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))),
      δ ≠ 0 ∧
      (∀ a, ∃ n : ℕ, ((δ : _ → _)^[n]) a = 0) ∧
      (∀ (d : ℤ) (a : Filtration.imagePiece φ d),
        ∃ b : Filtration.imagePiece φ (d + m),
          δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) = initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) (d + m) b) ∧
      (∀ (d : ℤ) (a : Filtration.imagePiece φ d),
        D a = 0 → δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) = 0) := by
  obtain ⟨m, i, _, _, hDi, hshift⟩ :=
    Filtration.exists_attained_derivation_imagePiece_shift φ hφ hsep D hD
  let shift : ∀ d (a : A), a ∈ Filtration.imagePiece φ d →
      D a ∈ Filtration.imagePiece φ (d + m) := fun d a ha => hshift d ha
  refine ⟨m, gradedDerivation _ D m shift (Filtration.imagePiece_mono φ), ?_,
    gradedDerivation_locallyNilpotent _ D m shift _ hln, ?_, ?_⟩
  · exact gradedDerivation_ne_zero _ D m shift _
      (Filtration.monomialWeight (Finsupp.single i 1))
      ⟨φ (X i), Filtration.image_monomial_mem φ (Finsupp.single i 1) 1⟩ hDi
  · intro d a
    exact ⟨⟨D a, shift d a a.property⟩,
      gradedDerivation_initial _ D m shift _ d a⟩
  · intro d a ha
    exact gradedDerivation_initial_eq_zero _ D m shift _ d a ha

/-- A nonzero element outside the degree-zero part has a nonzero initial form
of strictly positive integer degree. -/
theorem exists_positive_initial
    (F : ℤ → Submodule k A) [SetLike.GradedMonoid F] (hmono : Monotone F)
    (hext : ∀ a : A, ∃ d : ℤ, a ∈ F d) (hsep : (⨅ d : ℤ, F d) = ⊥)
    {a : A} (ha : a ∉ F 0) :
    ∃ (d : ℤ) (hd : a ∈ F d), 0 < d ∧
      initial F hmono d ⟨a, hd⟩ ≠ 0 := by
  have hane : a ≠ 0 := by
    intro h
    exact ha (h ▸ (F 0).zero_mem)
  obtain ⟨d, hd, hprev⟩ := IntegerFiltration.exists_initial_index
    (fun d => (F d : Set A)) (fun _ _ h => hmono h) hext
    (IntegerFiltration.separated_of_iInf_eq_bot F hsep) hane
  have hdpos : 0 < d := by
    by_contra hn
    exact ha (hmono (by omega : d ≤ 0) hd)
  exact ⟨d, hd, hdpos, fun h => hprev ((initial_eq_zero_iff F hmono d _).mp h)⟩

/-- The first obstruction step for a polynomial coordinate system containing
the distinguished negative-weight generator.  It supplies, on the actual
Rees associated graded ring, a nonzero homogeneous locally nilpotent derivation
annihilating that generator's initial form and a nonzero positive-degree
initial form. -/
theorem coordinate_produces_leading_lnd
    [Nontrivial A]
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (hφ : Function.Surjective φ)
    (hsep : (⨅ d : ℤ, Filtration.imagePiece φ d) = ⊥)
    (hproper : degreeZeroSubalgebra (Filtration.imagePiece φ) ≠ ⊤)
    (e : MvPolynomial (Fin 4) k ≃ₐ[k] A) (hp : e (X 0) = φ (X 0)) :
    ∃ (m : ℤ) (δ : Derivation k
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))),
      δ ≠ 0 ∧
      (∀ a, ∃ n : ℕ, ((δ : _ → _)^[n]) a = 0) ∧
      (∀ (d : ℤ) (a : Filtration.imagePiece φ d),
        ∃ b : Filtration.imagePiece φ (d + m),
          δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) = initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) (d + m) b) ∧
      δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) (-1)
        ⟨φ (X 0), Filtration.image_X_zero_mem_neg_one φ⟩) = 0 ∧
      ∃ (d : ℤ) (a : Filtration.imagePiece φ d), 0 < d ∧
        initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a ≠ 0 ∧ δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) = 0 := by
  have hp0 : e (X 0) ∈ degreeZeroSubalgebra (Filtration.imagePiece φ) := by
    rw [hp]
    exact Filtration.imagePiece_mono φ (by decide : (-1 : ℤ) ≤ 0)
      (Filtration.image_X_zero_mem_neg_one φ)
  obtain ⟨D, hD, hln, hDp, j, _, hj, hDj⟩ :=
    CoordinateDerivation.exists_lnd_invariant_outside (by decide : 2 < 4)
      e (degreeZeroSubalgebra (Filtration.imagePiece φ)) hproper 0 hp0
  obtain ⟨m, δ, hδ, hδln, hhom, hinv⟩ := exists_leading_lnd φ hφ hsep D hD hln
  obtain ⟨d, hd, hdpos, hinit⟩ := exists_positive_initial
    (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ)
    (Filtration.exists_mem_imagePiece φ hφ) hsep hj
  refine ⟨m, δ, hδ, hδln, hhom, ?_, d, ⟨e (X j), hd⟩, hdpos, hinit, ?_⟩
  · apply hinv
    simpa only [hp] using hDp
  · exact hinv d ⟨e (X j), hd⟩ hDj

/-- In the noetherian-domain source setting, separation is a proved consequence
of the nonunit negative-weight generator, not an extra obstruction assumption. -/
theorem coordinate_produces_leading_lnd_of_nonunit
    [IsNoetherianRing A] [IsDomain A]
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (hφ : Function.Surjective φ)
    (hpunit : ¬ IsUnit (φ (X 0)))
    (hproper : degreeZeroSubalgebra (Filtration.imagePiece φ) ≠ ⊤)
    (e : MvPolynomial (Fin 4) k ≃ₐ[k] A) (hp : e (X 0) = φ (X 0)) :
    ∃ (m : ℤ) (δ : Derivation k
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))),
      δ ≠ 0 ∧
      (∀ a, ∃ n : ℕ, ((δ : _ → _)^[n]) a = 0) ∧
      (∀ (d : ℤ) (a : Filtration.imagePiece φ d),
        ∃ b : Filtration.imagePiece φ (d + m),
          δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) = initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) (d + m) b) ∧
      δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) (-1)
        ⟨φ (X 0), Filtration.image_X_zero_mem_neg_one φ⟩) = 0 ∧
      ∃ (d : ℤ) (a : Filtration.imagePiece φ d), 0 < d ∧
        initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a ≠ 0 ∧ δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) = 0 :=
  coordinate_produces_leading_lnd φ hφ
    (Filtration.iInf_imagePiece_eq_bot φ hpunit) hproper e hp

/-- When coordinates are supplied, the noetherian-domain and nonunit facts
required for separation follow from that coordinate equivalence.  Thus the
only filtration input still needed is properness of its degree-zero part,
which the graded-presentation theorem supplies. -/
theorem coordinate_produces_leading_lnd_of_noetherian_domain
    [IsNoetherianRing k] [IsDomain k]
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (hφ : Function.Surjective φ)
    (hproper : degreeZeroSubalgebra (Filtration.imagePiece φ) ≠ ⊤)
    (e : MvPolynomial (Fin 4) k ≃ₐ[k] A) (hp : e (X 0) = φ (X 0)) :
    ∃ (m : ℤ) (δ : Derivation k
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))
      (Gr (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ))),
      δ ≠ 0 ∧
      (∀ a, ∃ n : ℕ, ((δ : _ → _)^[n]) a = 0) ∧
      (∀ (d : ℤ) (a : Filtration.imagePiece φ d),
        ∃ b : Filtration.imagePiece φ (d + m),
          δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) =
            initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) (d + m) b) ∧
      δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) (-1)
        ⟨φ (X 0), Filtration.image_X_zero_mem_neg_one φ⟩) = 0 ∧
      ∃ (d : ℤ) (a : Filtration.imagePiece φ d), 0 < d ∧
        initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a ≠ 0 ∧
        δ (initial (Filtration.imagePiece φ) (Filtration.imagePiece_mono φ) d a) = 0 := by
  let : IsDomain A := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  let : IsNoetherianRing A :=
    isNoetherianRing_of_ringEquiv (MvPolynomial (Fin 4) k) e.toRingEquiv
  have hpunit : ¬ IsUnit (φ (X 0)) := by
    intro hu
    have hX : IsUnit (X (0 : Fin 4) : MvPolynomial (Fin 4) k) := by
      have hu' := hu.map e.symm
      simpa only [← hp, AlgEquiv.symm_apply_apply] using hu'
    exact not_isUnit_zero (by simpa only [eval_X] using hX.map (eval (fun _ => (0 : k))))
  exact coordinate_produces_leading_lnd_of_nonunit φ hφ hpunit hproper e hp

end StableCoordinate.FilteredRees

end OAI
end
end

section
section
namespace OAI

/-!
# Factorial closure of the kernel of a locally nilpotent derivation

This file formalizes `bun:factorial-closure` from Section 4 of the paper, using the highest nonzero iterates and the general Leibniz rule.
No exponential/action correspondence is needed for this elementary step.
-/

namespace StableCoordinate

open Finset Function

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- A derivation is locally nilpotent if each element is killed by some iterate. -/
def IsLocallyNilpotent (D : Derivation k A A) : Prop :=
  ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0

/-- The general Leibniz formula for a ring derivation, with natural binomial coefficients. -/
theorem derivation_iterate_mul (D : Derivation k A A) (n : ℕ) (a b : A) :
    (D : A → A)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n,
        n.choose ij.1 • ((D : A → A)^[ij.1] a * (D : A → A)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A)
      (fun i j => (D : A → A)^[i] a * (D : A → A)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul,
      Derivation.leibniz, smul_eq_mul, smul_add, sum_add_distrib, add_right_inj]
    apply sum_congr rfl
    rintro ⟨i, j⟩ hij
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    rw [mul_comm]

/-- Once an iterate vanishes, all later iterates vanish. -/
theorem derivation_iterate_eq_zero_of_le (D : Derivation k A A) {a : A} {m n : ℕ}
    (hm : (D : A → A)^[m] a = 0) (hmn : m ≤ n) :
    (D : A → A)^[n] a = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, Function.iterate_add_apply, hm]
  exact Function.iterate_fixed (map_zero D) r

/-- A nonzero locally nilpotent element has a last nonzero iterate. -/
theorem exists_last_nonzero_iterate (D : Derivation k A A) {a : A}
    (ha : a ≠ 0) (hnil : ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∃ m : ℕ, (D : A → A)^[m] a ≠ 0 ∧ (D : A → A)^[m + 1] a = 0 := by
  classical
  have hn : Nat.find hnil ≠ 0 := by
    intro h
    have := Nat.find_spec hnil
    rw [h, Function.iterate_zero_apply] at this
    exact ha this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, ?_, ?_⟩
  · exact Nat.find_min hnil (by omega)
  · simpa [hm] using Nat.find_spec hnil

/-- The only surviving term at the sum of the last possible derivative indices. -/
theorem derivation_iterate_top_mul (D : Derivation k A A) (a b : A) (m n : ℕ)
    (hm : (D : A → A)^[m + 1] a = 0)
    (hn : (D : A → A)^[n + 1] b = 0) :
    (D : A → A)^[m + n] (a * b) =
      (m + n).choose m • ((D : A → A)^[m] a * (D : A → A)^[n] b) := by
  rw [derivation_iterate_mul]
  apply sum_eq_single (m, n)
  · intro ij hij hne
    have hijsum := mem_antidiagonal.mp hij
    by_cases hi : m < ij.1
    · rw [derivation_iterate_eq_zero_of_le D hm (by omega), zero_mul, smul_zero]
    · have hj : n < ij.2 := by
        have hp : ij.1 ≠ m ∨ ij.2 ≠ n := by
          by_contra hp
          push Not at hp
          exact hne (Prod.ext hp.1 hp.2)
        omega
      rw [derivation_iterate_eq_zero_of_le D hn (by omega), mul_zero, smul_zero]
  · simp

/-- The kernel of a locally nilpotent derivation on a characteristic-zero domain
is factorially closed. This is `bun:factorial-closure` from the source. -/
theorem lnd_factorial_closure [IsDomain A] [CharZero A]
    (D : Derivation k A A) (hD : IsLocallyNilpotent D) {a b : A}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : D (a * b) = 0) :
    D a = 0 ∧ D b = 0 := by
  obtain ⟨m, hm, hm'⟩ := exists_last_nonzero_iterate D ha (hD a)
  obtain ⟨n, hn, hn'⟩ := exists_last_nonzero_iterate D hb (hD b)
  have hmn : m + n = 0 := by
    by_contra hmn
    have hz : (D : A → A)^[m + n] (a * b) = 0 :=
      derivation_iterate_eq_zero_of_le D (m := 1) (by simpa using hab) (by omega)
    rw [derivation_iterate_top_mul D a b m n hm' hn', nsmul_eq_mul] at hz
    have hchoose : ((m + n).choose m : A) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : m ≤ m + n)).ne'
    exact (mul_ne_zero hchoose (mul_ne_zero hm hn)) hz
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hmn
  simpa using And.intro hm' hn'

/-- The difference-of-squares step of the rigidity proof: fixing
`a²u²-d²` forces the three factors `a`, `d`, and `u` to be fixed. -/
theorem lnd_fixed_of_difference_of_squares [IsDomain A] [CharZero A]
    (D : Derivation k A A) (hD : IsLocallyNilpotent D) {a d u : A}
    (ha : a ≠ 0) (hu : u ≠ 0)
    (hminus : a * u - d ≠ 0) (hplus : a * u + d ≠ 0)
    (hv : D (a ^ 2 * u ^ 2 - d ^ 2) = 0) :
    D a = 0 ∧ D d = 0 ∧ D u = 0 := by
  have hprod : D ((a * u - d) * (a * u + d)) = 0 := by
    rw [show (a * u - d) * (a * u + d) = a ^ 2 * u ^ 2 - d ^ 2 by ring]
    exact hv
  obtain ⟨hm, hp⟩ := lnd_factorial_closure D hD hminus hplus hprod
  rw [map_sub] at hm
  rw [map_add] at hp
  have htwo : (2 : A) ≠ 0 := by norm_num
  have hau : D (a * u) = 0 := by
    apply (mul_eq_zero.mp (show (2 : A) * D (a * u) = 0 by
      calc
        (2 : A) * D (a * u) = (D (a * u) - D d) + (D (a * u) + D d) := by ring
        _ = 0 := by rw [hm, hp, add_zero])).resolve_left htwo
  have hd : D d = 0 := by simpa [hau] using hp
  obtain ⟨ha', hu'⟩ := lnd_factorial_closure D hD ha hu hau
  exact ⟨ha', hd, hu'⟩

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Homogeneous transport from the actual Rees algebra to the degeneration

The concrete presentation equivalence preserves every integer degree in both
directions.  This is proved from homogeneous polynomial representatives and
the exact lower-step criterion for initial forms.  Consequently actual leading
derivations, including their nonzero positive-degree invariants, transport to
the canonical degeneration ring without any additional grading assumptions.
-/

noncomputable section

namespace StableCoordinate.ReesToDegeneration

open MvPolynomial Obstruction Filtration FilteredRees
open GradedPresentationMap AssociatedGradedPresentation WeightedInitial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Homogeneous source polynomials belong to their exact filtration piece. -/
theorem homogeneous_mem_piece {p : P k 5} {d : ℤ}
    (hp : p.IsWeightedHomogeneous presentationWeight d) : p ∈ piece k d := by
  rw [piece_eq_boundedSubmodule]
  exact fun m hm => (hp hm).le

/-- Removing the degree-`d` part of a bounded source polynomial lowers its
filtration index by one, even if `d` is negative. -/
theorem sub_top_mem_piece {p : P k 5} {d : ℤ} (hp : p ∈ piece k d) :
    p - weightedHomogeneousComponent presentationWeight d p ∈ piece k (d - 1) := by
  rw [piece_eq_boundedSubmodule] at hp ⊢
  exact bounded_sub_top hp

/-- The homogeneous component's symbol is exactly the symbol of any bounded
representative in the same degree. -/
theorem sourceInitial_eq_gradedMap_component
    (φ : P k 5 →ₐ[k] A) (d : ℤ) (p : piece k d) :
    sourceInitial φ d p =
      gradedMap φ (weightedHomogeneousComponent presentationWeight d (p : P k 5)) := by
  let q := weightedHomogeneousComponent presentationWeight d (p : P k 5)
  have hqhom : q.IsWeightedHomogeneous presentationWeight d :=
    weightedHomogeneousComponent_isWeightedHomogeneous d (p : P k 5)
  have hq : q ∈ piece k d := homogeneous_mem_piece hqhom
  have hsub : (p : P k 5) - q ∈ piece k (d - 1) := sub_top_mem_piece p.property
  have hinit : sourceInitial φ d p = sourceInitial φ d ⟨q, hq⟩ := by
    apply sub_eq_zero.mp
    rw [← map_sub (sourceInitial φ d)]
    rw [sourceInitial_apply, initial_eq_zero_iff]
    exact ⟨(p : P k 5) - q, hsub, rfl⟩
  rw [hinit, sourceInitial_apply]
  symm
  apply gradedMap_of_homogeneous
  intro m hm
  rw [AssociatedGradedPresentation.monomialWeight_eq_weight]
  exact hqhom (mem_support_iff.mp hm)

/-- Every initial form has a homogeneous polynomial representative in exactly
the same integer degree. -/
theorem initial_has_homogeneous_representative
    (φ : P k 5 →ₐ[k] A) (d : ℤ) (a : imagePiece φ d) :
    ∃ p : P k 5, p.IsWeightedHomogeneous presentationWeight d ∧
      gradedMap φ p = initial (imagePiece φ) (imagePiece_mono φ) d a := by
  rcases a with ⟨a, p, hp, rfl⟩
  refine ⟨weightedHomogeneousComponent presentationWeight d p,
    weightedHomogeneousComponent_isWeightedHomogeneous d p, ?_⟩
  exact (sourceInitial_eq_gradedMap_component φ d ⟨p, hp⟩).symm

variable (k) [IsDomain k]

/-- The concrete quotient equivalence preserves a homogeneous piece in both
directions; its image is precisely the set of degree-`d` initial forms. -/
theorem mem_gPiece_iff (d : ℤ) (g : G k) :
    g ∈ gPiece k d ↔ ∃ a : imagePiece (quotientMap k) d,
      associatedGradedEquiv k g =
        initial (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k)) d a := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.IsWeightedHomogeneous presentationWeight d := hp
    refine ⟨⟨quotientMap k p, p, homogeneous_mem_piece hp', rfl⟩, ?_⟩
    change associatedGradedEquiv k (Ideal.Quotient.mk (idealG k) p) = _
    rw [associatedGradedEquiv_mk]
    apply gradedMap_of_homogeneous
    intro m hm
    rw [AssociatedGradedPresentation.monomialWeight_eq_weight]
    exact hp' (mem_support_iff.mp hm)
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, he⟩ := initial_has_homogeneous_representative (quotientMap k) d a
    have hg : g = Ideal.Quotient.mk (idealG k) p := by
      apply (associatedGradedEquiv k).injective
      rw [ha, associatedGradedEquiv_mk, ← he]
    rw [hg]
    exact mk_mem_gPiece k hp

/-- The actual degree-zero source subalgebra is proper: the initial symbol of
the positive-weight variable `F` (index three) is provably nonzero. -/
theorem source_degreeZeroSubalgebra_ne_top :
    degreeZeroSubalgebra (imagePiece (quotientMap k)) ≠ ⊤ := by
  have hne : associatedGradedEquiv k (gX k 3) ≠ 0 := by
    intro h
    exact gX_ne_zero k 3 ((associatedGradedEquiv k).injective (by simpa using h))
  rw [associatedGradedEquiv_gX] at hne
  exact degreeZeroSubalgebra_ne_top_of_initial_ne_zero
    (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k))
    (by simp [monomialWeight] : 0 < monomialWeight (Finsupp.single (3 : Fin 5) 1))
    (variableElement (quotientMap k) 3) hne

/-- Conjugation through the proved, concrete associated-graded equivalence. -/
def transportDerivation (D : Derivation k (associatedGraded k) (associatedGraded k)) :
    Derivation k (G k) (G k) :=
  CoordinateDerivation.transport (associatedGradedEquiv k).symm D

@[simp] theorem transportDerivation_apply
    (D : Derivation k (associatedGraded k) (associatedGraded k)) (g : G k) :
    transportDerivation k D g =
      (associatedGradedEquiv k).symm (D (associatedGradedEquiv k g)) := rfl

/-- Local nilpotence is retained under the concrete transport. -/
theorem transportDerivation_locallyNilpotent
    (D : Derivation k (associatedGraded k) (associatedGraded k))
    (hD : IsLocallyNilpotent (k := k) (A := associatedGraded k) D) :
    IsLocallyNilpotent (transportDerivation k D) := by
  unfold transportDerivation IsLocallyNilpotent
  exact CoordinateDerivation.transport_locallyNilpotent _ D hD

/-- A nonzero leading derivation remains nonzero in the canonical presentation. -/
theorem transportDerivation_ne_zero
    (D : Derivation k (associatedGraded k) (associatedGraded k)) (hD : D ≠ 0) :
    transportDerivation k D ≠ 0 := by
  unfold transportDerivation
  exact CoordinateDerivation.transport_ne_zero _ D hD

/-- The integer shift on initial forms is the actual `gPiece` shift on the
canonical degeneration, with no reversal or truncation of negative degrees. -/
theorem transportDerivation_homogeneous
    (D : Derivation k (associatedGraded k) (associatedGraded k)) (m : ℤ)
    (hD : ∀ (d : ℤ) (a : imagePiece (quotientMap k) d),
      ∃ b : imagePiece (quotientMap k) (d + m),
        D (initial (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k)) d a) =
          initial (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k)) (d + m) b) :
    ∀ (d : ℤ) (g : G k), g ∈ gPiece k d →
      transportDerivation k D g ∈ gPiece k (d + m) := by
  intro d g hg
  obtain ⟨a, ha⟩ := (mem_gPiece_iff k d g).mp hg
  obtain ⟨b, hb⟩ := hD d a
  refine (mem_gPiece_iff k (d + m) _).mpr ⟨b, ?_⟩
  simp only [transportDerivation_apply, AlgEquiv.apply_symm_apply, ha, hb]

/-- The negative distinguished symbol is exactly the image of `gX 0`. -/
theorem associatedGradedEquiv_p :
    associatedGradedEquiv k (gX k 0) =
      initial (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k)) (-1)
        ⟨quotientMap k (X 0), image_X_zero_mem_neg_one (quotientMap k)⟩ := by
  rw [associatedGradedEquiv_gX]
  unfold initial
  congr 1
  apply Subtype.ext
  simp [homogeneous, monomialWeight, variableElement]

/-- A hypothetical polynomial coordinate system in the source ring produces
the exact nonzero homogeneous LND and positive homogeneous invariant needed
by the canonical degeneration-to-quadric argument.  Properness, separation,
and homogeneous compatibility are all proved, not added as assumptions. -/
theorem coordinate_produces_degeneration_lnd [IsNoetherianRing k]
    (e : P k 4 ≃ₐ[k] Obstruction.A k) (hp : e (X 0) = aX k 0) :
    ∃ (m : ℤ) (D : Derivation k (G k) (G k)),
      D ≠ 0 ∧ IsLocallyNilpotent D ∧
      (∀ (n : ℤ) (g : G k), g ∈ gPiece k n → D g ∈ gPiece k (n + m)) ∧
      D (gX k 0) = 0 ∧
      ∃ (d : ℤ) (η : G k), 0 < d ∧ η ∈ gPiece k d ∧ η ≠ 0 ∧ D η = 0 := by
  obtain ⟨m, δ, hδ, hln, hshift, hpδ, d, a, hd, hane, haδ⟩ :=
    coordinate_produces_leading_lnd_of_noetherian_domain
      (quotientMap k) (fun a => Ideal.Quotient.mk_surjective a)
      (source_degreeZeroSubalgebra_ne_top k) e hp
  refine ⟨m, transportDerivation k δ, transportDerivation_ne_zero k δ hδ,
    transportDerivation_locallyNilpotent k δ hln,
    transportDerivation_homogeneous k δ m hshift, ?_,
    d, (associatedGradedEquiv k).symm
      (initial (imagePiece (quotientMap k)) (imagePiece_mono (quotientMap k)) d a),
    hd, ?_, ?_, ?_⟩
  · rw [transportDerivation_apply, associatedGradedEquiv_p, hpδ, map_zero]
  · exact (mem_gPiece_iff k d _).mpr ⟨a, (associatedGradedEquiv k).apply_symm_apply _⟩
  · intro h
    apply hane
    have he := congrArg (associatedGradedEquiv k) h
    simpa only [AlgEquiv.apply_symm_apply, map_zero] using he
  · rw [transportDerivation_apply, AlgEquiv.apply_symm_apply, haδ, map_zero]

end StableCoordinate.ReesToDegeneration

end

end OAI
end
end

section
section
namespace OAI

/-!
# The localized graded presentation

This file constructs the actual algebra equivalence
`G[p⁻¹] ≃ₐ[k] (B k)[T;T⁻¹]` from Section 3.  No domain hypothesis is
needed for this explicit coordinate calculation.
-/

namespace StableCoordinate.LaurentPresentation
open MvPolynomial
open StableCoordinate.Obstruction

variable (k : Type*) [CommRing k]

noncomputable def xG : G k := gX k 1 ^ 2 - gX k 2 ^ 2 + gX k 0 * gX k 3
noncomputable def yG : G k := gX k 1 + xG k * (xG k + gX k 2 ^ 2)
noncomputable def zG : G k := gX k 1 * xG k + gX k 0 * gX k 4

private theorem quadric_identity {R : Type*} [CommRing R] (p s u F J : R) :
    let x := s ^ 2 - u ^ 2 + p * F
    let y := s + x * (x + u ^ 2)
    let z := s * x + p * J
    x * y - z * (z + 1) =
      p * (x ^ 2 * F - (1 + 2 * s * x) * J - p * J ^ 2) := by
  dsimp
  ring

 theorem quadricG : xG k * yG k - zG k * (zG k + 1) = 0 := by
  have h : xG k ^ 2 * gX k 3 - (1 + 2 * gX k 1 * xG k) * gX k 4 -
      gX k 0 * gX k 4 ^ 2 = 0 := by
    simpa [gX, Hstar, xP, xG, map_ofNat] using mk_Hstar k
  change (let x := gX k 1 ^ 2 - gX k 2 ^ 2 + gX k 0 * gX k 3
          let y := gX k 1 + x * (x + gX k 2 ^ 2)
          let z := gX k 1 * x + gX k 0 * gX k 4
          x * y - z * (z + 1)) = 0
  rw [quadric_identity]
  change gX k 0 * (xG k ^ 2 * gX k 3 - (1 + 2 * gX k 1 * xG k) * gX k 4 -
      gX k 0 * gX k 4 ^ 2) = 0
  rw [h, mul_zero]

/-- The source's degree-zero quadric algebra maps into its graded presentation. -/
noncomputable def baseMap : B k →ₐ[k] G k :=
  Ideal.Quotient.liftₐ (idealB k) (aeval ![xG k, yG k, zG k, gX k 2]) (by
    change Ideal.span {quadricRelation k} ≤ RingHom.ker
      (aeval ![xG k, yG k, zG k, gX k 2]).toRingHom
    apply Ideal.span_le.mpr
    rintro r (rfl : r = quadricRelation k)
    change (aeval ![xG k, yG k, zG k, gX k 2]) (quadricRelation k) = 0
    simpa [quadricRelation] using quadricG k)

@[simp] theorem baseMap_bX (i : Fin 4) :
    baseMap k (bX k i) = ![xG k, yG k, zG k, gX k 2] i := by
  change (aeval ![xG k, yG k, zG k, gX k 2]) (X i) = _
  simp

@[simp] theorem baseMap_sB : baseMap k (sB k) = gX k 1 := by
  simp [sB, yG]

@[simp] theorem baseMap_f0 : baseMap k (f0 k) = gX k 0 * gX k 3 := by
  simp [f0, xG]
  ring

@[simp] theorem baseMap_g0 : baseMap k (g0 k) = gX k 0 * gX k 4 := by
  simp [g0, zG]

abbrev Laurent := LaurentPolynomial (B k)
abbrev Localized := Localization.Away (gX k 0)

noncomputable def localMap : G k →ₐ[k] Localized k :=
  IsScalarTower.toAlgHom k (G k) (Localized k)

noncomputable def localParameter : (Localized k)ˣ where
  val := localMap k (gX k 0)
  inv := IsLocalization.Away.invSelf (gX k 0)
  val_inv := IsLocalization.Away.mul_invSelf (gX k 0)
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (gX k 0)

noncomputable def fromLaurent : Laurent k →ₐ[k] Localized k where
  __ := LaurentPolynomial.eval₂ ((localMap k).comp (baseMap k)).toRingHom (localParameter k)
  commutes' r := by
    change LaurentPolynomial.eval₂ ((localMap k).comp (baseMap k)).toRingHom
      (localParameter k) (algebraMap k (Laurent k) r) = algebraMap k (Localized k) r
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    exact ((localMap k).comp (baseMap k)).commutes r

@[simp] theorem fromLaurent_C (r : B k) :
    fromLaurent k (LaurentPolynomial.C r) = localMap k (baseMap k r) :=
  LaurentPolynomial.eval₂_C _ _ r

@[simp] theorem fromLaurent_T (n : ℤ) :
    fromLaurent k (LaurentPolynomial.T n) = ((localParameter k) ^ n).val :=
  LaurentPolynomial.eval₂_T _ _ n

@[simp] theorem fromLaurent_T_one :
    fromLaurent k (LaurentPolynomial.T 1) = localMap k (gX k 0) := by
  simp [localParameter]

@[simp] theorem fromLaurent_T_neg_one :
    fromLaurent k (LaurentPolynomial.T (-1)) = IsLocalization.Away.invSelf (gX k 0) := by
  simp [localParameter]
  rfl

noncomputable def laurentValues : Fin 5 → Laurent k :=
  ![LaurentPolynomial.T 1, LaurentPolynomial.C (sB k), LaurentPolynomial.C (bX k 3),
    LaurentPolynomial.C (f0 k) * LaurentPolynomial.T (-1),
    LaurentPolynomial.C (g0 k) * LaurentPolynomial.T (-1)]

private theorem cancel_T (r : B k) :
    (LaurentPolynomial.T 1 : Laurent k) * (LaurentPolynomial.C r * LaurentPolynomial.T (-1)) =
      LaurentPolynomial.C r := by
  calc
    LaurentPolynomial.T 1 * (LaurentPolynomial.C r * LaurentPolynomial.T (-1)) =
        LaurentPolynomial.C r * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
    _ = LaurentPolynomial.C r := by rw [← LaurentPolynomial.T_add]; simp

private theorem value_x :
    laurentValues k 1 ^ 2 - laurentValues k 2 ^ 2 +
      laurentValues k 0 * laurentValues k 3 = LaurentPolynomial.C (bX k 0) := by
  change LaurentPolynomial.C (sB k) ^ 2 - LaurentPolynomial.C (bX k 3) ^ 2 +
    LaurentPolynomial.T 1 * (LaurentPolynomial.C (f0 k) * LaurentPolynomial.T (-1)) = _
  rw [cancel_T]
  simp only [f0, map_add, map_sub, map_pow]
  ring

private theorem value_y :
    laurentValues k 1 +
      (LaurentPolynomial.C (bX k 0) : Laurent k) *
        (LaurentPolynomial.C (bX k 0) + laurentValues k 2 ^ 2) =
      LaurentPolynomial.C (bX k 1) := by
  change LaurentPolynomial.C (sB k) + LaurentPolynomial.C (bX k 0) *
    (LaurentPolynomial.C (bX k 0) + LaurentPolynomial.C (bX k 3) ^ 2) = _
  simp only [sB, map_sub, map_mul, map_add, map_pow]
  ring

private theorem value_z :
    laurentValues k 1 * LaurentPolynomial.C (bX k 0) +
      laurentValues k 0 * laurentValues k 4 = LaurentPolynomial.C (bX k 2) := by
  change LaurentPolynomial.C (sB k) * LaurentPolynomial.C (bX k 0) +
    LaurentPolynomial.T 1 * (LaurentPolynomial.C (g0 k) * LaurentPolynomial.T (-1)) = _
  rw [cancel_T]
  simp only [g0, map_sub, map_mul]
  ring

private theorem laurentValues_relation :
    (let x := laurentValues k 1 ^ 2 - laurentValues k 2 ^ 2 +
      laurentValues k 0 * laurentValues k 3
     x ^ 2 * laurentValues k 3 - (1 + 2 * laurentValues k 1 * x) *
       laurentValues k 4 - laurentValues k 0 * laurentValues k 4 ^ 2) = 0 := by
  let e := (let x := laurentValues k 1 ^ 2 - laurentValues k 2 ^ 2 +
      laurentValues k 0 * laurentValues k 3
     x ^ 2 * laurentValues k 3 - (1 + 2 * laurentValues k 1 * x) *
       laurentValues k 4 - laurentValues k 0 * laurentValues k 4 ^ 2)
  have he : laurentValues k 0 * e = 0 := by
    dsimp only [e]
    rw [← quadric_identity (laurentValues k 0) (laurentValues k 1) (laurentValues k 2)
      (laurentValues k 3) (laurentValues k 4)]
    rw [value_x, value_y, value_z]
    have h := congrArg (LaurentPolynomial.C : B k →+* Laurent k) (b_relation k)
    simpa using h
  change e = 0
  calc
    e = LaurentPolynomial.T (-1) * (laurentValues k 0 * e) := by
      change e = LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 * e)
      rw [← mul_assoc, ← LaurentPolynomial.T_add]
      simp
    _ = 0 := by rw [he, mul_zero]

noncomputable def toLaurentBase : G k →ₐ[k] Laurent k :=
  Ideal.Quotient.liftₐ (idealG k) (aeval (laurentValues k)) (by
    change Ideal.span {Hstar k} ≤ RingHom.ker (aeval (laurentValues k)).toRingHom
    apply Ideal.span_le.mpr
    rintro r (rfl : r = Hstar k)
    change (aeval (laurentValues k)) (Hstar k) = 0
    simpa only [Hstar, xP, map_sub, map_add, map_mul, map_pow, map_one,
      map_ofNat, aeval_X] using laurentValues_relation k)

@[simp] theorem toLaurentBase_gX (i : Fin 5) :
    toLaurentBase k (gX k i) = laurentValues k i := by
  change (aeval (laurentValues k)) (X i) = laurentValues k i
  simp

theorem toLaurentBase_parameter_isUnit : IsUnit (toLaurentBase k (gX k 0)) := by
  rw [toLaurentBase_gX]
  exact LaurentPolynomial.isUnit_T (R := B k) 1

noncomputable def toLaurent : Localized k →ₐ[k] Laurent k :=
  IsLocalization.Away.liftAlgHom (A := k) (S := Localized k) (P := Laurent k)
    (gX k 0) (f := toLaurentBase k) (toLaurentBase_parameter_isUnit k)

@[simp] theorem toLaurent_localMap (r : G k) :
    toLaurent k (localMap k r) = toLaurentBase k r :=
  IsLocalization.Away.lift_eq (S := Localized k) (gX k 0)
    (toLaurentBase_parameter_isUnit k) r

@[simp] theorem toLaurentBase_xG :
    toLaurentBase k (xG k) = LaurentPolynomial.C (bX k 0) := by
  simpa only [xG, map_add, map_sub, map_pow, map_mul, toLaurentBase_gX] using value_x k

@[simp] theorem toLaurentBase_yG :
    toLaurentBase k (yG k) = LaurentPolynomial.C (bX k 1) := by
  simpa only [yG, map_add, map_mul, map_pow, toLaurentBase_xG, toLaurentBase_gX]
    using value_y k

@[simp] theorem toLaurentBase_zG :
    toLaurentBase k (zG k) = LaurentPolynomial.C (bX k 2) := by
  simpa only [zG, map_add, map_mul, toLaurentBase_xG, toLaurentBase_gX] using value_z k

 theorem toLaurentBase_comp_baseMap :
    (toLaurentBase k).comp (baseMap k) =
      IsScalarTower.toAlgHom k (B k) (Laurent k) := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  change toLaurentBase k (baseMap k (bX k i)) = LaurentPolynomial.C (bX k i)
  fin_cases i <;> simp [laurentValues]

@[simp] theorem toLaurentBase_baseMap (r : B k) :
    toLaurentBase k (baseMap k r) = LaurentPolynomial.C r :=
  DFunLike.congr_fun (toLaurentBase_comp_baseMap k) r

private theorem parameter_cancel (r : Localized k) :
    (localMap k (gX k 0) * r) * IsLocalization.Away.invSelf (gX k 0) = r := by
  calc
    (localMap k (gX k 0) * r) * IsLocalization.Away.invSelf (gX k 0) =
        r * (localMap k (gX k 0) * IsLocalization.Away.invSelf (gX k 0)) := by ring
    _ = r := by rw [show localMap k (gX k 0) * IsLocalization.Away.invSelf (gX k 0) = 1 from
        IsLocalization.Away.mul_invSelf (gX k 0), mul_one]

 theorem fromLaurent_comp_toLaurentBase :
    (fromLaurent k).comp (toLaurentBase k) = localMap k := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  change fromLaurent k (toLaurentBase k (gX k i)) = localMap k (gX k i)
  fin_cases i
  · simp [laurentValues, localParameter]
  · simp [laurentValues]
  · simp [laurentValues]
  · simp only [toLaurentBase_gX]
    change fromLaurent k (LaurentPolynomial.C (f0 k) * LaurentPolynomial.T (-1)) = _
    rw [map_mul, fromLaurent_C, fromLaurent_T_neg_one, baseMap_f0, map_mul, parameter_cancel]
    rfl
  · simp only [toLaurentBase_gX]
    change fromLaurent k (LaurentPolynomial.C (g0 k) * LaurentPolynomial.T (-1)) = _
    rw [map_mul, fromLaurent_C, fromLaurent_T_neg_one, baseMap_g0, map_mul, parameter_cancel]
    rfl

@[simp] theorem fromLaurent_toLaurentBase (r : G k) :
    fromLaurent k (toLaurentBase k r) = localMap k r :=
  DFunLike.congr_fun (fromLaurent_comp_toLaurentBase k) r

@[simp] theorem toLaurent_invSelf :
    toLaurent k (IsLocalization.Away.invSelf (gX k 0)) = LaurentPolynomial.T (-1) := by
  have h := congrArg (toLaurent k) (IsLocalization.Away.mul_invSelf
    (S := Localized k) (gX k 0))
  change toLaurent k (localMap k (gX k 0) * IsLocalization.Away.invSelf (gX k 0)) =
    toLaurent k 1 at h
  simp only [map_mul, map_one, toLaurent_localMap, toLaurentBase_gX] at h
  change LaurentPolynomial.T 1 * toLaurent k (IsLocalization.Away.invSelf (gX k 0)) = 1 at h
  calc
    toLaurent k (IsLocalization.Away.invSelf (gX k 0)) =
        LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 *
          toLaurent k (IsLocalization.Away.invSelf (gX k 0))) := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add]
      simp
    _ = LaurentPolynomial.T (-1) := by rw [h, mul_one]

private theorem laurent_hom_ext {R S : Type*} [CommRing R] [CommRing S]
    {f g : LaurentPolynomial R →+* S}
    (hC : ∀ a, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1))
    (hTi : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1))) : f = g := by
  apply RingHom.ext
  intro r
  refine LaurentPolynomial.induction_on r hC ?_ ?_ ?_
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro n a h
    rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul f, map_mul g, h, hT]
  · intro n a h
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul f, map_mul g, h, hTi]

 theorem toLaurent_comp_fromLaurent :
    (toLaurent k).comp (fromLaurent k) = AlgHom.id k (Laurent k) := by
  apply AlgHom.coe_ringHom_injective
  apply laurent_hom_ext (R := B k) (S := Laurent k)
  · intro r
    change toLaurent k (fromLaurent k (LaurentPolynomial.C r)) = LaurentPolynomial.C r
    simp
  · change toLaurent k (fromLaurent k (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1
    rw [fromLaurent_T_one, toLaurent_localMap, toLaurentBase_gX]
    rfl
  · change toLaurent k (fromLaurent k (LaurentPolynomial.T (-1))) = LaurentPolynomial.T (-1)
    rw [fromLaurent_T_neg_one, toLaurent_invSelf]

 theorem fromLaurent_comp_toLaurent :
    (fromLaurent k).comp (toLaurent k) = AlgHom.id k (Localized k) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (gX k 0))
  apply RingHom.ext
  intro r
  change fromLaurent k (toLaurent k (localMap k r)) = localMap k r
  simp

/-- The exact Laurent presentation of the localized graded hypersurface. -/
noncomputable def equiv : Localized k ≃ₐ[k] Laurent k :=
  AlgEquiv.ofAlgHom (toLaurent k) (fromLaurent k)
    (toLaurent_comp_fromLaurent k) (fromLaurent_comp_toLaurent k)

@[simp] theorem equiv_apply (r : Localized k) : equiv k r = toLaurent k r := rfl
@[simp] theorem equiv_symm_apply (r : Laurent k) : (equiv k).symm r = fromLaurent k r := rfl

/-- Every source generator has the required explicit Laurent image. -/
@[simp] theorem equiv_localMap_gX (i : Fin 5) :
    equiv k (localMap k (gX k i)) = laurentValues k i := by simp

/-- The quadric subalgebra becomes precisely the constant Laurent polynomials. -/
@[simp] theorem equiv_localMap_baseMap (r : B k) :
    equiv k (localMap k (baseMap k r)) = LaurentPolynomial.C r := by simp

end StableCoordinate.LaurentPresentation

end OAI
end
end

section
section
namespace OAI

/-!
# Localization of locally nilpotent derivations at invariants

This module proves the localization step used twice in the manuscript:
Section 3 after equation (gr:iterate), and Section 5 before the univariate
locally nilpotent derivation argument.  Denominators are required to be
annihilated by the derivation; there is no characteristic or domain assumption
for the extension and its local nilpotence.
-/

noncomputable section

namespace StableCoordinate
namespace LocalizationLND

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (D : Derivation k A A) (M : Submonoid A)
variable (hM : ∀ m : M, D (m : A) = 0)

include hM

private theorem numerator_wellDefined {a c : A} {b d : M}
    (h : Localization.r M (a, b) (c, d)) :
    Localization.mk (D a) b = Localization.mk (D c) d := by
  apply Localization.mk_eq_mk_iff.mpr
  obtain ⟨e, he⟩ := Localization.r_iff_exists.mp h
  apply Localization.r_iff_exists.mpr
  refine ⟨e, ?_⟩
  have hd := congrArg D he
  simpa only [Derivation.leibniz, hM, smul_eq_mul, mul_zero, zero_mul,
    add_zero, zero_add] using hd

/-- On fractions with invariant denominators the extension differentiates only
the numerator. -/
def localizeFun (x : Localization M) : Localization M :=
  Localization.liftOn x (fun a b => Localization.mk (D a) b)
    (numerator_wellDefined D M hM)

@[simp] theorem localizeFun_mk (a : A) (b : M) :
    localizeFun D M hM (Localization.mk a b) = Localization.mk (D a) b := rfl

private theorem localizeFun_add (x y : Localization M) :
    localizeFun D M hM (x + y) = localizeFun D M hM x + localizeFun D M hM y := by
  induction x using Localization.induction_on with | H x =>
  induction y using Localization.induction_on with | H y =>
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Localization.add_mk, localizeFun_mk, map_add,
    Derivation.leibniz, hM, smul_eq_mul, mul_zero, add_zero]

private theorem localizeFun_one : localizeFun D M hM 1 = 0 := by
  rw [← Localization.mk_one, localizeFun_mk, D.map_one_eq_zero, Localization.mk_zero]

private theorem localizeFun_mul (x y : Localization M) :
    localizeFun D M hM (x * y) =
      x * localizeFun D M hM y + y * localizeFun D M hM x := by
  induction x using Localization.induction_on with | H x =>
  induction y using Localization.induction_on with | H y =>
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Localization.mk_mul, localizeFun_mk, Derivation.leibniz, smul_eq_mul]
  rw [mul_comm d b, Localization.add_mk_self]

private theorem localizeFun_algebraMap (r : k) :
    localizeFun D M hM (algebraMap k (Localization M) r) = 0 := by
  rw [← Localization.mk_algebraMap, localizeFun_mk, D.map_algebraMap, Localization.mk_zero]

/-- Extend a derivation to a localization whose denominators it annihilates. -/
def localize : Derivation k (Localization M) (Localization M) where
  toFun := localizeFun D M hM
  map_add' := localizeFun_add D M hM
  map_smul' r x := by
    simp only [Algebra.smul_def, RingHom.id_apply, localizeFun_mul,
      localizeFun_algebraMap, mul_zero, add_zero]
  map_one_eq_zero' := localizeFun_one D M hM
  leibniz' x y := by
    change localizeFun D M hM (x * y) =
      x * localizeFun D M hM y + y * localizeFun D M hM x
    exact localizeFun_mul D M hM x y

@[simp] theorem localize_mk (a : A) (b : M) :
    localize D M hM (Localization.mk a b) = Localization.mk (D a) b := rfl

@[simp] theorem localize_algebraMap (a : A) :
    localize D M hM (algebraMap A (Localization M) a) =
      algebraMap A (Localization M) (D a) := rfl

/-- Iteration continues to differentiate only the numerator. -/
theorem localize_iterate_mk (n : ℕ) (a : A) (b : M) :
    (localize D M hM : Localization M → Localization M)^[n] (Localization.mk a b) =
      Localization.mk ((D : A → A)^[n] a) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, localize_mk, Function.iterate_succ_apply']

/-- Local nilpotence is preserved on localization at invariant denominators. -/
theorem localize_locallyNilpotent
    (hD : ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∀ x : Localization M, ∃ n : ℕ,
      (localize D M hM : Localization M → Localization M)^[n] x = 0 := by
  intro x
  induction x using Localization.induction_on with | H x =>
  rcases x with ⟨a, b⟩
  obtain ⟨n, hn⟩ := hD a
  refine ⟨n, ?_⟩
  rw [localize_iterate_mk, hn, Localization.mk_zero]


omit hM

section Transport

variable {B : Type*} [CommRing B] [Algebra k B]

/-- Transport a derivation across an algebra equivalence. -/
def transport (e : A ≃ₐ[k] B) : Derivation k B B :=
  D.liftOfRightInverse e.apply_symm_apply (fun a ha => by
    have ha' : a = 0 := e.injective (ha.trans (map_zero e).symm)
    simp [ha'])

@[simp] theorem transport_apply (e : A ≃ₐ[k] B) (a : A) :
    transport D e (e a) = e (D a) :=
  Derivation.liftOfRightInverse_apply _ _ a

/-- Iteration commutes with transport. -/
theorem transport_iterate (e : A ≃ₐ[k] B) (n : ℕ) (a : A) :
    (transport D e : B → B)^[n] (e a) = e ((D : A → A)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, transport_apply, Function.iterate_succ_apply']

/-- Local nilpotence is independent of the chosen algebra presentation. -/
theorem transport_locallyNilpotent (e : A ≃ₐ[k] B)
    (hD : ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∀ b : B, ∃ n : ℕ, (transport D e : B → B)^[n] b = 0 := by
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  obtain ⟨n, hn⟩ := hD a
  exact ⟨n, by rw [transport_iterate, hn, map_zero]⟩

end Transport

section AnyLocalization
include hM

variable (S : Type*) [CommRing S] [Algebra A S] [IsLocalization M S]
  [Algebra k S] [IsScalarTower k A S]

/-- Extend to any algebra satisfying the localization universal property. -/
def localizeTo : Derivation k S S :=
  transport (localize D M hM) ((Localization.algEquiv M S).restrictScalars k)

@[simp] theorem localizeTo_mk' (a : A) (b : M) :
    localizeTo D M hM S (IsLocalization.mk' S a b) = IsLocalization.mk' S (D a) b := by
  change transport (localize D M hM) ((Localization.algEquiv M S).restrictScalars k)
    (IsLocalization.mk' S a b) = _
  rw [← Localization.algEquiv_mk, ← AlgEquiv.restrictScalars_apply k, transport_apply]
  change Localization.algEquiv M S (localize D M hM (Localization.mk a b)) = _
  rw [localize_mk, Localization.algEquiv_mk]

@[simp] theorem localizeTo_algebraMap (a : A) :
    localizeTo D M hM S (algebraMap A S a) = algebraMap A S (D a) := by
  rw [← IsLocalization.mk'_one (S := S) (M := M) a, localizeTo_mk',
    IsLocalization.mk'_one]

/-- The extension to any localization is locally nilpotent. -/
theorem localizeTo_locallyNilpotent
    (hD : ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∀ s : S, ∃ n : ℕ, (localizeTo D M hM S : S → S)^[n] s = 0 :=
  transport_locallyNilpotent _ _ (localize_locallyNilpotent D M hM hD)

end AnyLocalization


omit hM

section Away

variable (a : A) (ha : D a = 0)

include ha in
/-- Killing one element implies killing all powers used as denominators. -/
theorem annihilates_powers : ∀ m : Submonoid.powers a, D (m : A) = 0 := by
  rintro ⟨m, hm⟩
  obtain ⟨n, rfl⟩ := hm
  simp only [Derivation.leibniz_pow, ha, smul_zero]

variable (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away a S] [Algebra k S] [IsScalarTower k A S]

/-- The common special case of localization at one invariant element. -/
def localizeAway : Derivation k S S :=
  localizeTo D (Submonoid.powers a) (annihilates_powers D a ha) S

@[simp] theorem localizeAway_algebraMap (b : A) :
    localizeAway D a ha S (algebraMap A S b) = algebraMap A S (D b) :=
  localizeTo_algebraMap D (Submonoid.powers a) (annihilates_powers D a ha) S b

/-- Localization at a single invariant preserves local nilpotence. -/
theorem localizeAway_locallyNilpotent
    (hD : ∀ b : A, ∃ n : ℕ, (D : A → A)^[n] b = 0) :
    ∀ s : S, ∃ n : ℕ, (localizeAway D a ha S : S → S)^[n] s = 0 :=
  localizeTo_locallyNilpotent D (Submonoid.powers a) (annihilates_powers D a ha) S hD

end Away

end LocalizationLND
end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# Elementary certificates for the graded hypersurface

The negative-coordinate proof uses localization away from `p`.  This file
establishes that `p` is regular in the actual graded hypersurface quotient,
using the exact relation rather than a domain assumption.  It also supplies
localization-domain descent and nonvanishing certificates for the five
specified homogeneous generators.
-/

noncomputable section

namespace StableCoordinate.GradedRelationSanity

open MvPolynomial

section General

variable {R : Type*} [CommRing R] [DecompositionMonoid R]

/-- A coefficient relatively prime to a principal relation stays regular modulo it. -/
theorem quotient_mem_nonZeroDivisors {h p : R} (hr : IsRelPrime h p) :
    Ideal.Quotient.mk (Ideal.span ({h} : Set R)) p ∈
      nonZeroDivisors (R ⧸ Ideal.span ({h} : Set R)) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hr.dvd_of_dvd_mul_left hx

/-- Localization away from such a regular element is injective. -/
theorem quotient_away_injective {h p : R} (hr : IsRelPrime h p)
    (S : Type*) [CommRing S] [Algebra (R ⧸ Ideal.span ({h} : Set R)) S]
    [IsLocalization.Away (Ideal.Quotient.mk (Ideal.span ({h} : Set R)) p) S] :
    Function.Injective (algebraMap (R ⧸ Ideal.span ({h} : Set R)) S) := by
  apply IsLocalization.injective (M := Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span ({h} : Set R)) p)) S
  rintro _ ⟨n, rfl⟩
  exact pow_mem (quotient_mem_nonZeroDivisors hr) n

end General

section Actual

open StableCoordinate.Obstruction

variable (k : Type*) [Field k]

/-- `p` does not divide the displayed highest relation: specialize to (0,0,0,0,1). -/
theorem p_not_dvd_Hstar : ¬ (X 0 : P k 5) ∣ Hstar k := by
  rintro ⟨q, hq⟩
  have h := congrArg (eval (![0, 0, 0, 0, 1] : Fin 5 → k)) hq
  simp [Hstar, xP, Matrix.cons_val] at h

/-- The independent variable `p` is irreducible, hence relatively prime to `Hstar`. -/
theorem Hstar_relPrime_p : IsRelPrime (Hstar k) (X 0 : P k 5) := by
  have hp : Irreducible (X 0 : P k 5) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv k 4)).mp
    rw [finSuccEquiv_X_zero]
    exact Polynomial.irreducible_X
  exact (hp.isRelPrime_iff_not_dvd.mpr (p_not_dvd_Hstar k)).symm

/-- The canonical map from `G` into its `p`-localization is injective. -/
theorem G_away_injective (S : Type*) [CommRing S] [Algebra (G k) S]
    [IsLocalization.Away (gX k 0) S] : Function.Injective (algebraMap (G k) S) := by
  let : Algebra (P k 5 ⧸ Ideal.span ({Hstar k} : Set (P k 5))) S :=
    ‹Algebra (G k) S›
  let : IsLocalization.Away
      (Ideal.Quotient.mk (Ideal.span ({Hstar k} : Set (P k 5))) (X 0)) S :=
    ‹IsLocalization.Away (gX k 0) S›
  exact quotient_away_injective (Hstar_relPrime_p k) S

end Actual

end StableCoordinate.GradedRelationSanity

end

end OAI
end
end

section
section
namespace OAI

/-!
# Transport of the actual graded-hypersurface derivation to its Laurent model

This is the concrete bridge between the graded leading derivation and descent
to the quadric.  The invariant denominator is the actual generator `gX k 0`;
all maps use the explicit equivalence proved in `LaurentPresentation`.
-/

namespace StableCoordinate.LaurentDerivationTransport
open StableCoordinate.Obstruction StableCoordinate.LaurentPresentation

section General
variable {k : Type*} [CommRing k]
variable (D : Derivation k (G k) (G k)) (hp : D (gX k 0) = 0)

/-- Extend to the actual `p`-localization and transport to the Laurent model. -/
noncomputable def lift : Derivation k (LaurentPresentation.Laurent k)
    (LaurentPresentation.Laurent k) :=
  LocalizationLND.transport (B := LaurentPresentation.Laurent k)
    (LocalizationLND.localizeAway D (gX k 0) hp (Localized k))
    (LaurentPresentation.equiv k)

/-- Intertwining holds on every element of the actual graded presentation. -/
theorem lift_intertwine (r : G k) :
    lift D hp (toLaurentBase k r) = toLaurentBase k (D r) := by
  have h := LocalizationLND.transport_apply (B := LaurentPresentation.Laurent k)
    (LocalizationLND.localizeAway D (gX k 0) hp (Localized k))
    (LaurentPresentation.equiv k) (localMap k r)
  change lift D hp (LaurentPresentation.equiv k (localMap k r)) =
    LaurentPresentation.equiv k
      (LocalizationLND.localizeAway D (gX k 0) hp (Localized k) (localMap k r)) at h
  have hlocal : LocalizationLND.localizeAway D (gX k 0) hp (Localized k) (localMap k r) =
      localMap k (D r) := LocalizationLND.localizeAway_algebraMap D (gX k 0) hp (Localized k) r
  simpa only [hlocal, equiv_apply, toLaurent_localMap] using h

/-- The distinguished Laurent variable is invariant. -/
@[simp] theorem lift_T_one : lift D hp (LaurentPolynomial.T 1) = 0 := by
  have h := lift_intertwine D hp (gX k 0)
  rw [hp, map_zero, toLaurentBase_gX] at h
  exact h

/-- Invariant source elements remain invariant after Laurent transport. -/
theorem lift_kills (r : G k) (hr : D r = 0) :
    lift D hp (toLaurentBase k r) = 0 := by rw [lift_intertwine, hr, map_zero]

/-- Local nilpotence needs no additional domain or characteristic hypothesis. -/
theorem lift_locallyNilpotent
    (hD : ∀ r : G k, ∃ n : ℕ, (D : G k → G k)^[n] r = 0) :
    ∀ r : LaurentPresentation.Laurent k, ∃ n : ℕ,
      (lift D hp : LaurentPresentation.Laurent k → LaurentPresentation.Laurent k)^[n] r = 0 :=
  LocalizationLND.transport_locallyNilpotent (B := LaurentPresentation.Laurent k) _ _
    (LocalizationLND.localizeAway_locallyNilpotent D (gX k 0) hp (Localized k) hD)

end General

section Field
variable {k : Type*} [Field k]

/-- The literal source-to-Laurent map is injective; no `IsDomain G` circularity. -/
theorem toLaurentBase_injective : Function.Injective (toLaurentBase k) := by
  intro a b h
  apply GradedRelationSanity.G_away_injective k (Localized k)
  apply (LaurentPresentation.equiv k).injective
  change LaurentPresentation.equiv k (localMap k a) = LaurentPresentation.equiv k (localMap k b)
  simpa only [equiv_apply, toLaurent_localMap] using h

/-- A nonzero leading derivation cannot disappear under the concrete transport. -/
theorem lift_ne_zero (D : Derivation k (G k) (G k)) (hp : D (gX k 0) = 0)
    (hD : D ≠ 0) : lift D hp ≠ 0 := by
  intro hzero
  apply hD
  ext r
  apply toLaurentBase_injective
  have h := congrArg (fun E : Derivation k (LaurentPresentation.Laurent k)
      (LaurentPresentation.Laurent k) => E (toLaurentBase k r)) hzero
  simpa only [lift_intertwine, Derivation.zero_apply, map_zero] using h

/-- Source-invariant nonzero elements stay nonzero and invariant in the Laurent model. -/
theorem lift_nonzero_invariant (D : Derivation k (G k) (G k)) (hp : D (gX k 0) = 0)
    (r : G k) (hr : r ≠ 0) (hDr : D r = 0) :
    toLaurentBase k r ≠ 0 ∧ lift D hp (toLaurentBase k r) = 0 := by
  refine ⟨?_, lift_kills D hp r hDr⟩
  intro h
  apply hr
  apply toLaurentBase_injective
  simpa using h

end Field
end StableCoordinate.LaurentDerivationTransport

end OAI
end
end

section
section
namespace OAI

/-!
# Weighted polynomial evaluation in a Laurent polynomial algebra

The source convention has degree `T = -1`.  Consequently a variable of
integer weight `w i` is evaluated as a constant times `T (-w i)`.
This module supplies the graded compatibility needed when extending the
leading derivation to the source's Laurent localization.
-/

noncomputable section

namespace StableCoordinate.LaurentWeightedMap

open scoped LaurentPolynomial
open LaurentPolynomial

variable {k B σ : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- The polynomial map with prescribed homogeneous Laurent images. -/
def evaluate (w : σ → ℤ) (c : σ → B) : MvPolynomial σ k →ₐ[k] B[T;T⁻¹] :=
  MvPolynomial.aeval (fun i => C (c i) * T (-w i))

@[simp] theorem evaluate_X (w : σ → ℤ) (c : σ → B) (i : σ) :
    evaluate w c (MvPolynomial.X i : MvPolynomial σ k) = C (c i) * T (-w i) := by
  simp [evaluate]

/-- The exact Laurent exponent of an evaluated monomial. -/
theorem evaluate_monomial (w : σ → ℤ) (c : σ → B) (d : σ →₀ ℕ) (r : k) :
    evaluate w c (MvPolynomial.monomial d r) =
      C (MvPolynomial.aeval c (MvPolynomial.monomial d r)) * T (-Finsupp.weight w d) := by
  classical
  simp only [evaluate, MvPolynomial.aeval_monomial, LaurentPolynomial.algebraMap_apply]
  simp only [← single_eq_C_mul_T, AddMonoidAlgebra.single_pow, Finsupp.prod,
    AddMonoidAlgebra.prod_single]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib, mul_assoc]

/-- Every polynomial homogeneous for the integer weights maps to a single
Laurent exponent.  The coefficient is its ordinary evaluation. -/
theorem evaluate_homogeneous (w : σ → ℤ) (c : σ → B)
    {p : MvPolynomial σ k} {m : ℤ} (hp : p.IsWeightedHomogeneous w m) :
    evaluate w c p = C (MvPolynomial.aeval c p) * T (-m) := by
  classical
  calc
    evaluate w c p = ∑ d ∈ p.support, evaluate w c (MvPolynomial.monomial d (p.coeff d)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    _ = ∑ d ∈ p.support, C (MvPolynomial.aeval c (MvPolynomial.monomial d (p.coeff d))) * T (-m) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [evaluate_monomial, hp (MvPolynomial.mem_support_iff.mp hd)]
    _ = C (MvPolynomial.aeval c p) * T (-m) := by
      rw [← Finset.sum_mul, ← map_sum, ← map_sum, ← p.as_sum]

/-- The graded compatibility is true for any polynomial map with these
generator images, not merely for the displayed evaluation map. -/
theorem map_homogeneous (w : σ → ℤ) (c : σ → B)
    (φ : MvPolynomial σ k →ₐ[k] B[T;T⁻¹])
    (hφ : ∀ i : σ, φ (MvPolynomial.X i) = C (c i) * T (-w i))
    {p : MvPolynomial σ k} {m : ℤ} (hp : p.IsWeightedHomogeneous w m) :
    φ p = C (MvPolynomial.aeval c p) * T (-m) := by
  have heq : φ = evaluate w c := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [hφ, evaluate_X]
  rw [heq]
  exact evaluate_homogeneous w c hp

end StableCoordinate.LaurentWeightedMap

end

end OAI
end
end

section
section
namespace OAI

/-!
# Homogeneous locally nilpotent derivations on a Laurent polynomial ring

The degree convention in the manuscript is `deg τ = -1`. Thus a derivation
of degree `m` maps constants to Laurent monomials with exponent `-m`.
We use the exponent `q` directly, so the source application takes `q = -m`.
-/

noncomputable section

namespace StableCoordinate.LaurentDescent

open LaurentPolynomial Function
open scoped LaurentPolynomial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

@[simp]
theorem coeff_C_mul_T (a : A) (q i : ℤ) :
    (C a * T q : A[T;T⁻¹]).coeff i = if q = i then a else 0 := by
  rw [← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Vanishing of a derivation on `T` implies vanishing on every integral power. -/
theorem derivation_T_eq_zero (D : Derivation k A[T;T⁻¹] A[T;T⁻¹])
    (hT : D (T 1) = 0) (n : ℤ) : D (T n) = 0 := by
  have hneg : D (T (-1)) = 0 := by
    simpa [hT] using D.leibniz_invOf (T 1)
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [T_add, D.leibniz, hT, ih]
    simp
  | pred n ih =>
    rw [sub_eq_add_neg, T_add, D.leibniz, hneg, ih]
    simp

/-- Constants followed by a specified coefficient of the derivation. -/
def coefficientLinear (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ) : A →ₗ[k] A where
  toFun a := (D (C a)).coeff q
  map_add' a b := by simp
  map_smul' r a := by
    change (D ((IsScalarTower.toAlgHom k A A[T;T⁻¹]) (r • a))).coeff q = _
    rw [map_smul, Derivation.map_smul]
    rfl

/-- The precise homogeneous-on-constants condition needed for Laurent descent. -/
def HomogeneousOnConstants (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ) : Prop :=
  ∀ a : A, D (C a) = C ((D (C a)).coeff q) * T q

/-- The coefficient derivation obtained from a homogeneous Laurent derivation. -/
def descend (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) : Derivation k A A where
  toLinearMap := coefficientLinear D q
  map_one_eq_zero' := by simp [coefficientLinear]
  leibniz' a b := by
    change (D (C (a * b))).coeff q =
      a • (D (C b)).coeff q + b • (D (C a)).coeff q
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, hq a, hq b]
    have hmul (r s : A) : C r * (C s * T q : A[T;T⁻¹]) = C (r * s) * T q := by
      rw [map_mul, mul_assoc]
    simp only [hmul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T,
      ite_true, if_true, smul_eq_mul]

@[simp]
theorem descend_apply (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) (a : A) :
    descend D q hq a = (D (C a)).coeff q := rfl

/-- The defining homogeneous expression in terms of the descended derivation. -/
theorem derivation_C_eq (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) (a : A) :
    D (C a) = C (descend D q hq a) * T q := hq a

/-- A homogeneous Laurent derivation differentiates a monomial only through its coefficient. -/
theorem derivation_C_mul_T (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) (hT : D (T 1) = 0) (a : A) (j : ℤ) :
    D (C a * T j) = C (descend D q hq a) * T (q + j) := by
  rw [D.leibniz, derivation_T_eq_zero D hT, smul_zero, zero_add, smul_eq_mul,
    derivation_C_eq D q hq, mul_comm (T j), mul_T_assoc]

/-- The exact iterate formula; in the source `q=-m`. -/
theorem iterate_C (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) (hT : D (T 1) = 0) (a : A) (n : ℕ) :
    (D : A[T;T⁻¹] → A[T;T⁻¹])^[n] (C a) =
      C ((descend D q hq : A → A)^[n] a) * T ((n : ℤ) * q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivation_C_mul_T D q hq hT,
      Function.iterate_succ_apply']
    congr 2
    push_cast
    ring

/-- Local nilpotence descends from the Laurent ring to the coefficient ring. -/
theorem descend_locallyNilpotent (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) (hT : D (T 1) = 0)
    (hD : StableCoordinate.IsLocallyNilpotent D) :
    StableCoordinate.IsLocallyNilpotent (descend D q hq) := by
  intro a
  obtain ⟨n, hn⟩ := hD (C a)
  refine ⟨n, ?_⟩
  rw [iterate_C D q hq hT] at hn
  have hc := congrArg (fun p : A[T;T⁻¹] => p.coeff ((n : ℤ) * q)) hn
  simpa using hc

/-- A derivation on the Laurent ring is determined by constants and `T`. -/
theorem derivation_eq_zero_of_constants (D : Derivation k A[T;T⁻¹] A[T;T⁻¹])
    (hC : ∀ a : A, D (C a) = 0) (hT : D (T 1) = 0) : D = 0 := by
  apply Derivation.ext
  intro p
  change D p = 0
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => simp [map_add, hp, hp']
  | C_mul_T n a => simp [D.leibniz, hC, derivation_T_eq_zero D hT]

/-- Nonzero homogeneous Laurent derivations descend to nonzero derivations. -/
theorem descend_ne_zero (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) (hT : D (T 1) = 0) (hD : D ≠ 0) :
    descend D q hq ≠ 0 := by
  intro hE
  apply hD
  apply derivation_eq_zero_of_constants D ?_ hT
  intro a
  rw [derivation_C_eq D q hq, hE]
  simp

/-- An invariant Laurent monomial has invariant coefficient after descent. -/
theorem descend_invariant (D : Derivation k A[T;T⁻¹] A[T;T⁻¹]) (q : ℤ)
    (hq : HomogeneousOnConstants D q) (hT : D (T 1) = 0) {a : A} {j : ℤ}
    (ha : D (C a * T j) = 0) : descend D q hq a = 0 := by
  rw [derivation_C_mul_T D q hq hT] at ha
  have hc := congrArg (fun p : A[T;T⁻¹] => p.coeff (q + j)) ha
  simpa using hc

end StableCoordinate.LaurentDescent

end

end OAI
end
end

section
section
namespace OAI

/-!
# Homogeneity through the source's actual Laurent presentation

The integer grading on `G` is the quotient grading with generator weights
`(-1,0,0,1,1)`.  The canonical map into the Laurent algebra over the quadric
ring sends degree `n` to the single Laurent exponent `-n`.  In particular,
a homogeneous derivation of degree `m`, when intertwined with a derivation
on that Laurent algebra, satisfies the precise homogeneity hypothesis of
`LaurentDescent` with exponent `-m`.
-/

noncomputable section

namespace StableCoordinate.SourceLocalizedDerivation

open MvPolynomial LaurentPolynomial
open StableCoordinate.Obstruction
open scoped LaurentPolynomial

variable (k : Type*) [CommRing k]

/-- The coefficient part of the five canonical Laurent generator images. -/
def generatorCoefficients : Fin 5 → B k :=
  ![1, sB k, bX k 3, f0 k, g0 k]

/-- The canonical generator images have exactly the assigned integer weights. -/
theorem toLaurentBase_generator (i : Fin 5) :
    LaurentPresentation.toLaurentBase k (gX k i) =
      LaurentPolynomial.C (generatorCoefficients k i) *
        LaurentPolynomial.T (-presentationWeight i) := by
  fin_cases i <;>
    simp [LaurentPresentation.laurentValues, generatorCoefficients, presentationWeight]

/-- A homogeneous representative maps to its expected Laurent monomial. -/
theorem toLaurentBase_mk_homogeneous {p : P k 5} {n : ℤ}
    (hp : p.IsWeightedHomogeneous presentationWeight n) :
    LaurentPresentation.toLaurentBase k (Ideal.Quotient.mk (idealG k) p) =
      LaurentPolynomial.C (aeval (generatorCoefficients k) p) *
        LaurentPolynomial.T (-n) := by
  exact LaurentWeightedMap.map_homogeneous presentationWeight (generatorCoefficients k)
    ((LaurentPresentation.toLaurentBase k).comp (Ideal.Quotient.mkₐ k (idealG k)))
    (fun i => toLaurentBase_generator k i) hp

/-- The image of every homogeneous element has support at one Laurent exponent. -/
theorem toLaurentBase_coeff_eq_zero {r : G k} {n : ℤ}
    (hr : r ∈ gPiece k n) (j : ℤ) (hj : j ≠ -n) :
    (LaurentPresentation.toLaurentBase k r).coeff j = 0 := by
  obtain ⟨p, hp, rfl⟩ := hr
  change (LaurentPresentation.toLaurentBase k (Ideal.Quotient.mk (idealG k) p)).coeff j = 0
  rw [toLaurentBase_mk_homogeneous k hp, LaurentDescent.coeff_C_mul_T,
    ite_eq_right (Ne.symm hj)]

/-- The singleton-support statement in the exact normalization used by descent. -/
theorem toLaurentBase_homogeneous {r : G k} {n : ℤ}
    (hr : r ∈ gPiece k n) :
    LaurentPresentation.toLaurentBase k r =
      LaurentPolynomial.C ((LaurentPresentation.toLaurentBase k r).coeff (-n)) *
        LaurentPolynomial.T (-n) := by
  obtain ⟨p, hp, rfl⟩ := hr
  change LaurentPresentation.toLaurentBase k (Ideal.Quotient.mk (idealG k) p) =
    LaurentPolynomial.C
      ((LaurentPresentation.toLaurentBase k (Ideal.Quotient.mk (idealG k) p)).coeff (-n)) *
      LaurentPolynomial.T (-n)
  rw [toLaurentBase_mk_homogeneous k hp, LaurentDescent.coeff_C_mul_T, ite_eq_left rfl]

/-- The two constructions of the canonical quadric map agree. -/
theorem baseMap_eq_baseToDegeneration :
    LaurentPresentation.baseMap k = baseToDegeneration k := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  change LaurentPresentation.baseMap k (bX k i) = baseToDegeneration k (bX k i)
  simp only [LaurentPresentation.baseMap_bX, baseToDegeneration_bX]
  rfl

/-- The existing Laurent-presentation base map has degree-zero image. -/
theorem baseMap_mem_piece (b : B k) :
    LaurentPresentation.baseMap k b ∈ gPiece k 0 := by
  rw [baseMap_eq_baseToDegeneration]
  exact baseToDegeneration_mem_piece k b

/-- Actual homogeneous-degree transport gives the hypothesis of Laurent descent.
The intertwining identity is supplied by the invariant-localization construction.
-/
theorem homogeneousOnConstants_of_intertwining
    (D : Derivation k (G k) (G k))
    (δ : Derivation k (LaurentPresentation.Laurent k) (LaurentPresentation.Laurent k))
    (m : ℤ)
    (hD : ∀ (n : ℤ) (r : G k), r ∈ gPiece k n → D r ∈ gPiece k (n + m))
    (hintertwine : ∀ r : G k,
      δ (LaurentPresentation.toLaurentBase k r) = LaurentPresentation.toLaurentBase k (D r)) :
    LaurentDescent.HomogeneousOnConstants δ (-m) := by
  intro b
  have hDb : D (LaurentPresentation.baseMap k b) ∈ gPiece k m := by
    simpa using hD 0 (LaurentPresentation.baseMap k b) (baseMap_mem_piece k b)
  have hcompat := hintertwine (LaurentPresentation.baseMap k b)
  rw [LaurentPresentation.toLaurentBase_baseMap] at hcompat
  rw [hcompat]
  exact toLaurentBase_homogeneous k hDb

end StableCoordinate.SourceLocalizedDerivation

end

end OAI
end
end

section
section
namespace OAI

/-!
# Homogeneous pieces of an affine modification

For an ideal `I` of `R`, this file identifies the Laurent subalgebra
`R[T, I/T]` with the Laurent polynomials whose coefficient at exponent
`n` belongs to `I ^ max (-n) 0`.  The grading in the source is opposite
to the Laurent exponent, so its positive degree-`ℓ` piece is
`T^(-ℓ) I^ℓ`.
-/

noncomputable section

namespace StableCoordinate.ModificationPieces

open LaurentPolynomial
open scoped LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The coefficient realization of the extended Rees algebra `R[T,I/T]`. -/
def extendedRees (I : Ideal R) : Subalgebra R R[T;T⁻¹] where
  carrier := { p | ∀ n : ℤ, p.coeff n ∈ I ^ (-n).toNat }
  zero_mem' n := by simp
  one_mem' n := by
    change (C (1 : R)).coeff n ∈ I ^ (-n).toNat
    rw [C_apply]
    split_ifs with hn
    · subst n
      simp
    · exact Ideal.zero_mem _
  add_mem' hp hq n := by
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using
      (I ^ (-n).toNat).add_mem (hp n) (hq n)
  mul_mem' hp hq n := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    apply Ideal.sum_mem
    intro a ha
    apply Ideal.sum_mem
    intro b hb
    dsimp only
    by_cases hab : a + b = n
    · rw [ite_eq_left hab]
      have hprod := Ideal.mul_mem_mul (hp a) (hq b)
      rw [← pow_add] at hprod
      exact Ideal.pow_le_pow_right (by omega) hprod
    · rw [ite_eq_right hab]
      exact Ideal.zero_mem _
  algebraMap_mem' r n := by
    change (C r).coeff n ∈ I ^ (-n).toNat
    rw [C_apply]
    split_ifs with hn
    · subst n
      simp
    · exact Ideal.zero_mem _

@[simp]
theorem mem_extendedRees_iff (I : Ideal R) (p : R[T;T⁻¹]) :
    p ∈ extendedRees I ↔ ∀ n : ℤ, p.coeff n ∈ I ^ (-n).toNat :=
  Iff.rfl

theorem single_mem_extendedRees_iff (I : Ideal R) (n : ℤ) (r : R) :
    AddMonoidAlgebra.single n r ∈ extendedRees I ↔ r ∈ I ^ (-n).toNat := by
  constructor
  · intro h
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true, if_true] using h n
  · intro h i
    by_cases hi : n = i
    · subst i
      simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true, if_true] using h
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hi]
      exact Ideal.zero_mem _

/-- The Laurent subalgebra generated by `T` and `r/T` for `r ∈ I`. -/
def modification (I : Ideal R) : Subalgebra R R[T;T⁻¹] :=
  Algebra.adjoin R
    (insert (T 1) ((fun r : R => C r * T (-1)) '' (I : Set R)))

theorem T_one_mem_modification (I : Ideal R) :
    (T 1 : R[T;T⁻¹]) ∈ modification I :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem numerator_mem_modification {I : Ideal R} {r : R} (hr : r ∈ I) :
    C r * T (-1) ∈ modification I :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩)

theorem modification_le_extendedRees (I : Ideal R) :
    modification I ≤ extendedRees I := by
  apply Algebra.adjoin_le
  rintro p (rfl | ⟨r, hr, rfl⟩)
  · change AddMonoidAlgebra.single 1 1 ∈ extendedRees I
    rw [single_mem_extendedRees_iff]
    simp
  · dsimp only
    rw [← single_eq_C_mul_T]
    change AddMonoidAlgebra.single (-1) r ∈ extendedRees I
    rw [single_mem_extendedRees_iff]
    simpa using hr

/-- Every negative-exponent coefficient of a modification element lies in the
corresponding power of the center ideal. -/
theorem coefficient_mem_power {I : Ideal R} {p : R[T;T⁻¹]}
    (hp : p ∈ modification I) (ℓ : ℕ) :
    p.coeff (-(ℓ : ℤ)) ∈ I ^ ℓ := by
  have h := modification_le_extendedRees I hp (-(ℓ : ℤ))
  simpa using h

/-- Laurent homogeneity for the source convention `deg T = -1`. -/
def Homogeneous (ℓ : ℤ) (p : R[T;T⁻¹]) : Prop :=
  ∀ n : ℤ, n ≠ -ℓ → p.coeff n = 0

theorem eq_single_of_homogeneous {ℓ : ℤ} {p : R[T;T⁻¹]}
    (hp : Homogeneous ℓ p) :
    p = AddMonoidAlgebra.single (-ℓ) (p.coeff (-ℓ)) := by
  apply LaurentPolynomial.ext
  intro n
  by_cases hn : n = -ℓ
  · subst n
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_true, if_true]
  · rw [hp n hn]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (Ne.symm hn)]

namespace Homogeneous

end Homogeneous

/-- Every homogeneous positive-degree element has a numerator from the exact
power of the center ideal. -/
theorem homogeneous_numerator {I : Ideal R} {ℓ : ℕ} {p : R[T;T⁻¹]}
    (hp : p ∈ modification I) (hh : Homogeneous (ℓ : ℤ) p) :
    ∃ r ∈ I ^ ℓ, p = C r * T (-(ℓ : ℤ)) :=
  ⟨p.coeff (-(ℓ : ℤ)), coefficient_mem_power hp ℓ,
    (eq_single_of_homogeneous hh).trans (single_eq_C_mul_T _ _)⟩

/-- The nonzero-numerator form consumed by the coordinate obstruction. -/
theorem homogeneous_nonzero_numerator {I : Ideal R} {ℓ : ℕ} {p : R[T;T⁻¹]}
    (hp : p ∈ modification I) (hh : Homogeneous (ℓ : ℤ) p) (hne : p ≠ 0) :
    ∃ r ∈ I ^ ℓ, r ≠ 0 ∧ p = C r * T (-(ℓ : ℤ)) := by
  obtain ⟨r, hr, heq⟩ := homogeneous_numerator hp hh
  refine ⟨r, hr, ?_, heq⟩
  intro hzero
  apply hne
  simp [heq, hzero]

/-- In strictly positive degree the numerator lies in the center ideal itself. -/
theorem positive_nonzero_numerator {I : Ideal R} {ℓ : ℕ} {p : R[T;T⁻¹]}
    (hℓ : 0 < ℓ) (hp : p ∈ modification I)
    (hh : Homogeneous (ℓ : ℤ) p) (hne : p ≠ 0) :
    ∃ r ∈ I, r ≠ 0 ∧ p = C r * T (-(ℓ : ℤ)) := by
  obtain ⟨r, hr, hne, heq⟩ := homogeneous_nonzero_numerator hp hh hne
  exact ⟨r, Ideal.pow_le_self (Nat.ne_zero_of_lt hℓ) hr, hne, heq⟩

end StableCoordinate.ModificationPieces

end

end OAI
end
end

section
section
namespace OAI

/-!
# The degeneration embeds into the affine-modification Laurent model

This file uses the canonical source map from `LaurentPresentation` and
identifies its image with the extended Rees algebra.  Injectivity is supplied
by the separate localization/domain argument; it is not assumed here.
-/

noncomputable section

namespace StableCoordinate.ModificationEmbedding

open MvPolynomial
open scoped LaurentPolynomial

namespace LP
end LP

open Obstruction

variable (k : Type*) [CommRing k]

/-- Alias for the canonical source-ordered Laurent coordinate values. -/
abbrev values := LaurentPresentation.laurentValues k

/-- Polynomial evaluation before taking the degeneration quotient. -/
def polynomialMap : P k 5 →ₐ[k] LaurentPolynomial (B k) :=
  MvPolynomial.aeval (values k)

@[simp]
theorem polynomialMap_X (i : Fin 5) :
    polynomialMap k (X i) = values k i :=
  MvPolynomial.aeval_X _ _

/-- Alias for the canonical map from `G` to `B[τ,τ⁻¹]`. -/
abbrev toLaurent := LaurentPresentation.toLaurentBase k

@[simp]
theorem toLaurent_mk (p : P k 5) :
    toLaurent k (Ideal.Quotient.mk (idealG k) p) = polynomialMap k p :=
  rfl

@[simp]
theorem toLaurent_gX (i : Fin 5) :
    toLaurent k (gX k i) = values k i :=
  LaurentPresentation.toLaurentBase_gX k i

theorem values_mem (i : Fin 5) :
    values k i ∈ ModificationPieces.modification (I k) := by
  fin_cases i
  · exact ModificationPieces.T_one_mem_modification _
  · exact (ModificationPieces.modification (I k)).algebraMap_mem _
  · exact (ModificationPieces.modification (I k)).algebraMap_mem _
  · apply ModificationPieces.numerator_mem_modification
    exact Ideal.subset_span (by simp)
  · apply ModificationPieces.numerator_mem_modification
    exact Ideal.subset_span (by simp)

theorem polynomialMap_mem (p : P k 5) :
    polynomialMap k p ∈ ModificationPieces.modification (I k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp only [polynomialMap, MvPolynomial.aeval_C, LaurentPolynomial.algebraMap_apply]
      exact (ModificationPieces.modification (I k)).algebraMap_mem _
  | add p q hp hq =>
      rw [map_add]
      exact (ModificationPieces.modification (I k)).add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul, polynomialMap_X]
      exact (ModificationPieces.modification (I k)).mul_mem hp (values_mem k i)

/-- Every element of the actual source degeneration lands in the affine modification. -/
theorem toLaurent_mem (a : G k) :
    toLaurent k a ∈ ModificationPieces.modification (I k) := by
  induction a using Quotient.inductionOn with
  | h p => exact polynomialMap_mem k p

end StableCoordinate.ModificationEmbedding

end

end OAI
end
end

section
section
namespace OAI

/-!
# A homogeneous source invariant gives an invariant in the quadric center

This is the last passage in Section 3's coordinate obstruction.  Everything
here takes place in the literal source rings `G`, `B`, and `I`: the Laurent
extension is constructed, its homogeneity is proved from the source grading,
and its positive-degree invariant has a nonzero numerator in the actual center
ideal.  No domain or localization injectivity assumption is added to the
source data.
-/

noncomputable section

namespace StableCoordinate.SourceInvariant

open Obstruction
open LaurentPresentation

variable {k : Type*} [Field k]

/-- The final source-specific Laurent descent step.  A nonzero homogeneous
locally nilpotent derivation of the actual degeneration ring, fixing the
parameter and a nonzero positive-degree element, produces the nonzero
quadric derivation and center-ideal invariant required in the obstruction. -/
theorem exists_quadric_lnd_invariant
    (D : Derivation k (G k) (G k)) (m : ℤ)
    (hshift : ∀ (n : ℤ) (r : G k), r ∈ gPiece k n → D r ∈ gPiece k (n + m))
    (hD : IsLocallyNilpotent D) (hDne : D ≠ 0) (hp : D (gX k 0) = 0)
    {η : G k} {ℓ : ℤ} (hℓ : 0 < ℓ) (hη : η ∈ gPiece k ℓ)
    (hηne : η ≠ 0) (hDη : D η = 0) :
    ∃ E : Derivation k (B k) (B k),
      IsLocallyNilpotent E ∧ E ≠ 0 ∧
      ∃ h : B k, h ∈ I k ∧ h ≠ 0 ∧ E h = 0 := by
  let δ := LaurentDerivationTransport.lift D hp
  have hδhom : LaurentDescent.HomogeneousOnConstants δ (-m) :=
    SourceLocalizedDerivation.homogeneousOnConstants_of_intertwining k D δ m
      hshift (LaurentDerivationTransport.lift_intertwine D hp)
  have hδT : δ (LaurentPolynomial.T 1) = 0 :=
    LaurentDerivationTransport.lift_T_one D hp
  have hδ : IsLocallyNilpotent (k := k) (A := LaurentPolynomial (B k)) δ :=
    LaurentDerivationTransport.lift_locallyNilpotent D hp hD
  have hδne : δ ≠ 0 := LaurentDerivationTransport.lift_ne_zero D hp hDne
  obtain ⟨hηimage, hδη⟩ := LaurentDerivationTransport.lift_nonzero_invariant D hp η hηne hDη
  have hℓnat : (ℓ.toNat : ℤ) = ℓ := Int.toNat_of_nonneg (le_of_lt hℓ)
  have hℓpos : 0 < ℓ.toNat := by omega
  have hhom : ModificationPieces.Homogeneous (ℓ.toNat : ℤ) (toLaurentBase k η) := by
    rw [hℓnat]
    exact SourceLocalizedDerivation.toLaurentBase_coeff_eq_zero k hη
  obtain ⟨h, hhI, hhne, hηeq⟩ := ModificationPieces.positive_nonzero_numerator
    hℓpos (ModificationEmbedding.toLaurent_mem k η) hhom hηimage
  refine ⟨LaurentDescent.descend δ (-m) hδhom,
    LaurentDescent.descend_locallyNilpotent δ (-m) hδhom hδT hδ,
    LaurentDescent.descend_ne_zero δ (-m) hδhom hδT hδne, h, hhI, hhne, ?_⟩
  apply LaurentDescent.descend_invariant δ (-m) hδhom hδT
  rw [← hηeq]
  exact hδη

end StableCoordinate.SourceInvariant

end

end OAI
end
end

section
section
namespace OAI

/-! # The polynomial presentation in the canonical obstruction interface -/

namespace StableCoordinate.Obstruction

noncomputable section

/-- The exact canonical source hypersurface is the four-variable polynomial ring. -/
def sourcePresentation : A ℂ ≃ₐ[ℂ] StableCoordinate.R 4 :=
  Presentation.originalPresentation

@[simp] theorem sourcePresentation_p : sourcePresentation (aX ℂ 0) = StableCoordinate.f :=
  Presentation.originalPresentation_p

instance : IsDomain (A ℂ) :=
  sourcePresentation.toRingEquiv.toMulEquiv.isDomain (StableCoordinate.R 4)

instance : IsNoetherianRing (A ℂ) :=
  isNoetherianRing_of_ringEquiv (StableCoordinate.R 4) sourcePresentation.symm.toRingEquiv


/-- Coordinateness of the exact polynomial is equivalent to coordinateness of
the distinguished element in the source presentation, with arbitrary ambient
coordinate changes on both sides. -/
theorem f_coordinate_iff_source_coordinate :
    IsCoordinate (by decide : 0 < 4) StableCoordinate.f ↔
      ∃ e : A ℂ ≃ₐ[ℂ] StableCoordinate.R 4, e (aX ℂ 0) = MvPolynomial.X 0 := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨sourcePresentation.trans e, ?_⟩
    change e StableCoordinate.f = MvPolynomial.X 0 at he
    simpa only [AlgEquiv.trans_apply, sourcePresentation_p] using he
  · rintro ⟨e, he⟩
    refine ⟨sourcePresentation.symm.trans e, ?_⟩
    change e (sourcePresentation.symm StableCoordinate.f) = MvPolynomial.X 0
    rw [← sourcePresentation_p, AlgEquiv.symm_apply_apply]
    exact he

end
end StableCoordinate.Obstruction

end OAI
end
end

section
section
namespace OAI

/-!
# Literal-polynomial coordinate systems in the canonical source algebra

The source presentation carries exactly `aX 0` to the prescribed polynomial
`f`.  This reverses the presentation equivalence so a hypothetical coordinate
automorphism of the literal four-variable polynomial gives precisely the
coordinate-system direction used by the leading-derivation construction.
No ambient automorphism is restricted or excluded.
-/

namespace StableCoordinate.Obstruction

open MvPolynomial

/-- The exact coordinate predicate is equivalent to a polynomial coordinate
system on the canonical source algebra, with its first coordinate equal to `p`.
The equivalence quantifies over all ambient polynomial automorphisms. -/
theorem f_coordinate_iff_source_coordinate_system :
    IsCoordinate (by decide : 0 < 4) StableCoordinate.f ↔
      ∃ e : StableCoordinate.R 4 ≃ₐ[ℂ] A ℂ, e (X 0) = aX ℂ 0 := by
  rw [f_coordinate_iff_source_coordinate]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.symm, by rw [← he, AlgEquiv.symm_apply_apply]⟩
  · rintro ⟨e, he⟩
    exact ⟨e.symm, by rw [← he, AlgEquiv.symm_apply_apply]⟩

/-- A four-variable coordinate for the literal polynomial supplies the actual
source-coordinate equivalence needed by the negative proof. -/
theorem source_coordinate_system_of_f_coordinate
    (h : IsCoordinate (by decide : 0 < 4) StableCoordinate.f) :
    ∃ e : StableCoordinate.R 4 ≃ₐ[ℂ] A ℂ, e (X 0) = aX ℂ 0 :=
  f_coordinate_iff_source_coordinate_system.mp h

end StableCoordinate.Obstruction

end OAI
end
end

section
section
namespace OAI

/-!
# The source-coordinate hypothesis gives the actual quadric obstruction data

This assembles Section 3 with its literal polynomial input.  The associated
graded ring, its integer grading, the leading derivation, the Laurent
extension, and the positive center-ideal numerator are all concrete proved
constructions imported above.  The only hypothesis in the final theorem is
the coordinate hypothesis which the subsequent rigidity argument refutes.
-/

noncomputable section

namespace StableCoordinate.CoordinateToQuadric

open MvPolynomial Obstruction

/-- Over any field, a coordinate system on the source algebra with first
coordinate `p` produces a nonzero LND and nonzero invariant in the actual
quadric-center ideal. -/
theorem source_coordinate_produces_quadric_lnd
    (k : Type*) [Field k]
    (e : P k 4 ≃ₐ[k] A k) (hp : e (X 0) = aX k 0) :
    ∃ E : Derivation k (B k) (B k),
      IsLocallyNilpotent E ∧ E ≠ 0 ∧
      ∃ h : B k, h ∈ I k ∧ h ≠ 0 ∧ E h = 0 := by
  obtain ⟨m, D, hDne, hD, hshift, hpD, d, η, hd, hη, hηne, hDη⟩ :=
    ReesToDegeneration.coordinate_produces_degeneration_lnd k e hp
  exact SourceInvariant.exists_quadric_lnd_invariant D m hshift hD hDne hpD
    hd hη hηne hDη

/-- The literal degree-five polynomial's unrestricted four-variable coordinate
hypothesis produces precisely the obstruction data on `B` and `I`. -/
theorem f_coordinate_produces_quadric_lnd
    (hf : IsCoordinate (by decide : 0 < 4) StableCoordinate.f) :
    ∃ E : Derivation ℂ (B ℂ) (B ℂ),
      IsLocallyNilpotent E ∧ E ≠ 0 ∧
      ∃ h : B ℂ, h ∈ I ℂ ∧ h ≠ 0 ∧ E h = 0 := by
  obtain ⟨e, hp⟩ := source_coordinate_system_of_f_coordinate hf
  exact source_coordinate_produces_quadric_lnd ℂ e hp

end StableCoordinate.CoordinateToQuadric

end

end OAI
end
end

section
section
namespace OAI

/-!
# Domain properties of the two concrete auxiliary rings

The determinant equation and the quadric relation are irreducible primitive
linear polynomials in one of their variables.  This file proves their
principal ideals prime, and hence the corresponding affine coordinate rings
are domains, over every unique factorization domain.
-/

noncomputable section
namespace StableCoordinate.DeterminantDomain
open MvPolynomial

variable (k : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]

/-- Variables are ordered `a,d,b,c,u`. -/
def determinantRelation : MvPolynomial (Fin 5) k :=
  X 0 * X 3 - X 2 * X 1 - 1

/-- Variables are ordered `x,y,z,u`. -/
def quadricRelation : MvPolynomial (Fin 4) k :=
  X 0 * X 1 - X 2 * (X 2 + 1)

omit [UniqueFactorizationMonoid k] in
theorem determinantRelation_irreducible : Irreducible (determinantRelation k) := by
  have hrel : IsRelPrime (X (0 : Fin 5) : MvPolynomial (Fin 5) k)
      (-(X 2 * X 1 + 1)) := by
    apply (X_prime.irreducible).isRelPrime_iff_not_dvd.mpr
    intro h
    have he := map_dvd (eval (fun _ : Fin 5 => (0 : k))) h
    simp at he
  have hvars : (3 : Fin 5) ∉ (-(X 2 * X 1 + 1) : MvPolynomial (Fin 5) k).vars := by
    intro hv
    rw [vars_neg] at hv
    have hs := vars_add_subset (X 2 * X 1 : MvPolynomial (Fin 5) k) 1 hv
    have hm : (3 : Fin 5) ∉ (X 2 * X 1 : MvPolynomial (Fin 5) k).vars := by
      intro h
      have h := vars_mul (X 2 : MvPolynomial (Fin 5) k) (X 1) h
      simp at h
    simp [hm] at hs
  have h := irreducible_mul_X_add (X (0 : Fin 5) : MvPolynomial (Fin 5) k)
    (-(X 2 * X 1 + 1)) 3 (X_ne_zero 0) (by simp) hvars hrel
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [determinantRelation]
  ring

omit [UniqueFactorizationMonoid k] in
theorem quadricRelation_irreducible : Irreducible (quadricRelation k) := by
  have hrel : IsRelPrime (X (0 : Fin 4) : MvPolynomial (Fin 4) k)
      (-(X 2 * (X 2 + 1))) := by
    apply (X_prime.irreducible).isRelPrime_iff_not_dvd.mpr
    intro h
    have h : (X (0 : Fin 4) : MvPolynomial (Fin 4) k) ∣ X 2 * (X 2 + 1) := by
      simpa using h
    rcases X_prime.dvd_mul.mp h with h | h
    · simp [X_dvd_X] at h
    · have he := map_dvd (eval (fun _ : Fin 4 => (0 : k))) h
      simp at he
  have hvars : (1 : Fin 4) ∉ (-(X 2 * (X 2 + 1)) : MvPolynomial (Fin 4) k).vars := by
    intro hv
    rw [vars_neg] at hv
    have hm := vars_mul (X 2 : MvPolynomial (Fin 4) k) (X 2 + 1) hv
    have ha : (1 : Fin 4) ∉ (X 2 + 1 : MvPolynomial (Fin 4) k).vars := by
      intro h
      have h := vars_add_subset (X 2 : MvPolynomial (Fin 4) k) 1 h
      simp at h
    simp [ha] at hm
  simpa only [quadricRelation, sub_eq_add_neg] using
    irreducible_mul_X_add (X (0 : Fin 4) : MvPolynomial (Fin 4) k)
      (-(X 2 * (X 2 + 1))) 1 (X_ne_zero 0) (by simp) hvars hrel

/-- The actual determinant hypersurface ideal is prime. -/
theorem determinantIdeal_isPrime :
    (Ideal.span {determinantRelation k}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (determinantRelation_irreducible k).prime

/-- The actual quadric hypersurface ideal is prime. -/
theorem quadricIdeal_isPrime :
    (Ideal.span {quadricRelation k}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (quadricRelation_irreducible k).prime

/-- Coordinate ring of the determinant hypersurface, ordered `a,d,b,c,u`. -/
abbrev DeterminantRing :=
  MvPolynomial (Fin 5) k ⧸ Ideal.span {determinantRelation k}

/-- Coordinate ring of the quadric times the `u`-line, ordered `x,y,z,u`. -/
abbrev QuadricRing :=
  MvPolynomial (Fin 4) k ⧸ Ideal.span {quadricRelation k}

instance determinantRing_isDomain : IsDomain (DeterminantRing k) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (determinantIdeal_isPrime k)

instance quadricRing_isDomain : IsDomain (QuadricRing k) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (quadricIdeal_isPrime k)

end StableCoordinate.DeterminantDomain

end

end OAI
end
end

section
section
namespace OAI

/-!
# The determinant ring used in the coordinate obstruction

The independent variables are ordered `a,d,b,c,u`.  The only relation is
`a*c-b*d=1`.  This module records the quotient and its elementary universal
property; it makes no domain, localization, or rigidity assertion by assumption.
-/

namespace StableCoordinate.DeterminantRing

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev P := MvPolynomial (Fin 5) k

noncomputable def relation : P k := X 0 * X 3 - X 2 * X 1 - 1
noncomputable def relationIdeal : Ideal (P k) := Ideal.span {relation k}
abbrev C := P k ⧸ relationIdeal k

noncomputable def mk : P k →ₐ[k] C k := Ideal.Quotient.mkₐ k (relationIdeal k)
noncomputable def generator (i : Fin 5) : C k := mk k (X i)
noncomputable abbrev a : C k := generator k 0
noncomputable abbrev d : C k := generator k 1
noncomputable abbrev b : C k := generator k 2
noncomputable abbrev c : C k := generator k 3
noncomputable abbrev u : C k := generator k 4

@[simp] theorem mk_relation : mk k (relation k) = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem determinant_relation : a k * c k - b k * d k = 1 := by
  have h := mk_relation k
  simp only [relation, map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

variable {k}
variable {S : Type*} [CommRing S] [Algebra k S]

/-- The universal homomorphism out of the determinant quotient. -/
noncomputable def lift (A D B C U : S) (h : A * C - B * D = 1) :
    DeterminantRing.C k →ₐ[k] S :=
  Ideal.Quotient.liftₐ (relationIdeal k) (aeval ![A, D, B, C, U]) (by
    intro p hp
    have hs : relationIdeal k ≤ RingHom.ker (aeval ![A, D, B, C, U]).toRingHom := by
      rw [relationIdeal, Ideal.span_singleton_le_iff_mem]
      simp [RingHom.mem_ker, relation, h]
    exact hs hp)

@[simp] theorem lift_mk (A D B C U : S) (h : A * C - B * D = 1) (p : P k) :
    lift A D B C U h (mk k p) = aeval ![A, D, B, C, U] p := rfl

@[simp] theorem lift_a (A D B C U : S) (h : A * C - B * D = 1) :
    lift A D B C U h (a k) = A := by simp [a, generator]
@[simp] theorem lift_d (A D B C U : S) (h : A * C - B * D = 1) :
    lift A D B C U h (d k) = D := by simp [d, generator]
@[simp] theorem lift_b (A D B C U : S) (h : A * C - B * D = 1) :
    lift A D B C U h (b k) = B := by simp [b, generator]
@[simp] theorem lift_c (A D B C U : S) (h : A * C - B * D = 1) :
    lift A D B C U h (c k) = C := by simp [c, generator]
@[simp] theorem lift_u (A D B C U : S) (h : A * C - B * D = 1) :
    lift A D B C U h (u k) = U := by simp [u, generator]

@[ext] theorem hom_ext {f g : DeterminantRing.C k →ₐ[k] S}
    (ha : f (a k) = g (a k)) (hd : f (d k) = g (d k))
    (hb : f (b k) = g (b k)) (hc : f (c k) = g (c k))
    (hu : f (u k) = g (u k)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact ha
  · exact hd
  · exact hb
  · exact hc
  · exact hu

/-- The three-variable polynomial subalgebra appearing in the rigidity proof. -/
abbrev Base (k : Type*) [CommRing k] := MvPolynomial (Fin 3) k

/-- The base variables have order `a,d,u`. -/
noncomputable def baseMap : Base k →ₐ[k] DeterminantRing.C k :=
  aeval ![a k, d k, u k]

/-- The canonical polynomial coefficient-algebra structure, induced by `baseMap`. -/
noncomputable instance baseAlgebra : Algebra (Base k) (DeterminantRing.C k) :=
  baseMap.toRingHom.toAlgebra

instance baseScalarTower : IsScalarTower k (Base k) (DeterminantRing.C k) :=
  IsScalarTower.of_algHom (baseMap (k := k))

@[simp] theorem base_algebraMap (r : Base k) :
    algebraMap (Base k) (DeterminantRing.C k) r = baseMap r := rfl

@[simp] theorem baseMap_X0 : baseMap (X 0 : Base k) = a k := by simp [baseMap]
@[simp] theorem baseMap_X1 : baseMap (X 1 : Base k) = d k := by simp [baseMap]
@[simp] theorem baseMap_X2 : baseMap (X 2 : Base k) = u k := by simp [baseMap]

end StableCoordinate.DeterminantRing

end OAI
end
end

section
section
namespace OAI

/-!
# Domain instances for the canonical obstruction rings

Transparent adapters from the concrete prime-polynomial proofs in
`DeterminantDomain` to the exact rings used by the filtration and bundle modules.
-/

namespace StableCoordinate.Obstruction

variable (k : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]

instance idealB_isPrime : (idealB k).IsPrime := by
  change (Ideal.span {DeterminantDomain.quadricRelation k}).IsPrime
  exact DeterminantDomain.quadricIdeal_isPrime k

instance idealC_isPrime : (idealC k).IsPrime := by
  change (Ideal.span {DeterminantDomain.determinantRelation k}).IsPrime
  exact DeterminantDomain.determinantIdeal_isPrime k

instance B_isDomain : IsDomain (B k) := inferInstance

instance C_isDomain : IsDomain (C k) := inferInstance

end StableCoordinate.Obstruction

namespace StableCoordinate.DeterminantRing

variable (k : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]

instance relationIdeal_isPrime : (relationIdeal k).IsPrime := by
  change (Ideal.span {DeterminantDomain.determinantRelation k}).IsPrime
  exact DeterminantDomain.determinantIdeal_isPrime k

instance C_isDomain : IsDomain (C k) := inferInstance

end StableCoordinate.DeterminantRing

namespace StableCoordinate.Obstruction

open MvPolynomial

section Nonzero

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- Every determinant variable has a nonzero image, witnessed by an explicit
matrix of determinant one. -/
theorem cX_ne_zero (i : Fin 5) : cX k i ≠ 0 := by
  let φ : DeterminantRing.C k →ₐ[k] k :=
    DeterminantRing.lift (k := k) (1 : k) 1 0 1 1 (by ring)
  let ψ : DeterminantRing.C k →ₐ[k] k :=
    DeterminantRing.lift (k := k) (1 : k) 0 1 1 1 (by ring)
  intro hz
  fin_cases i
  · have h := congrArg φ hz
    change φ (DeterminantRing.a k) = φ 0 at h
    simp [φ] at h
  · have h := congrArg φ hz
    change φ (DeterminantRing.d k) = φ 0 at h
    simp [φ] at h
  · have h := congrArg ψ hz
    change ψ (DeterminantRing.b k) = ψ 0 at h
    simp [ψ] at h
  · have h := congrArg φ hz
    change φ (DeterminantRing.c k) = φ 0 at h
    simp [φ] at h
  · have h := congrArg φ hz
    change φ (DeterminantRing.u k) = φ 0 at h
    simp [φ] at h

end Nonzero

end StableCoordinate.Obstruction

end OAI
end
end

section
section
namespace OAI

/-!
# The first determinant coordinate is prime

This file proves the exact residual presentation obtained by setting `a=0`,
then its domain property. Consequently `a` is a prime element of the determinant
ring. Combined with the explicit `a`-chart, this is the algebraic input to the
prime-element localization criterion for unique factorization.
-/

namespace StableCoordinate.DeterminantPrimeA

open MvPolynomial
open DeterminantRing

noncomputable section

variable (k : Type*) [CommRing k]

/-- The residual relation after setting `a=0`; variables are `d,b,c,u`. -/
def residualRelation : MvPolynomial (Fin 4) k := X 1 * X 0 + 1

def residualIdeal : Ideal (MvPolynomial (Fin 4) k) := Ideal.span {residualRelation k}
abbrev ResidualRing := MvPolynomial (Fin 4) k ⧸ residualIdeal k

def residualMk : MvPolynomial (Fin 4) k →ₐ[k] ResidualRing k :=
  Ideal.Quotient.mkₐ k (residualIdeal k)

def rX (i : Fin 4) : ResidualRing k := residualMk k (X i)

theorem residual_relation : rX k 1 * rX k 0 + 1 = 0 := by
  have h : residualMk k (residualRelation k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa [residualRelation, rX] using h

def aIdeal : Ideal (C k) := Ideal.span {a k}
abbrev ModA := C k ⧸ aIdeal k

def modAMk : C k →ₐ[k] ModA k := Ideal.Quotient.mkₐ k (aIdeal k)

@[simp] theorem modAMk_a : modAMk k (a k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem modA_relation : modAMk k (b k) * modAMk k (d k) + 1 = 0 := by
  have h := congrArg (modAMk k) (determinant_relation k)
  simp only [map_sub, map_mul, map_one, modAMk_a] at h
  linear_combination -h

def toResidual : C k →ₐ[k] ResidualRing k :=
  DeterminantRing.lift (k := k) 0 (rX k 0) (rX k 1) (rX k 2) (rX k 3) (by
    have h := residual_relation k
    linear_combination -h)

@[simp] theorem toResidual_a : toResidual k (a k) = 0 := by simp [toResidual]
@[simp] theorem toResidual_d : toResidual k (d k) = rX k 0 := by simp [toResidual]
@[simp] theorem toResidual_b : toResidual k (b k) = rX k 1 := by simp [toResidual]
@[simp] theorem toResidual_c : toResidual k (c k) = rX k 2 := by simp [toResidual]
@[simp] theorem toResidual_u : toResidual k (u k) = rX k 3 := by simp [toResidual]

def modAToResidual : ModA k →ₐ[k] ResidualRing k :=
  Ideal.Quotient.liftₐ (aIdeal k) (toResidual k) (by
    intro p hp
    have h : aIdeal k ≤ RingHom.ker (toResidual k).toRingHom := by
      rw [aIdeal, Ideal.span_singleton_le_iff_mem]
      simp [RingHom.mem_ker]
    exact h hp)

@[simp] theorem modAToResidual_mk (p : C k) :
    modAToResidual k (modAMk k p) = toResidual k p := rfl

def residualToModA : ResidualRing k →ₐ[k] ModA k :=
  Ideal.Quotient.liftₐ (residualIdeal k)
    (aeval ![modAMk k (d k), modAMk k (b k), modAMk k (c k), modAMk k (u k)]) (by
      intro p hp
      have h : residualIdeal k ≤ RingHom.ker
          (aeval ![modAMk k (d k), modAMk k (b k), modAMk k (c k), modAMk k (u k)]).toRingHom := by
        rw [residualIdeal, Ideal.span_singleton_le_iff_mem]
        simp [RingHom.mem_ker, residualRelation, modA_relation]
      exact h hp)

@[simp] theorem residualToModA_rX (i : Fin 4) :
    residualToModA k (rX k i) =
      (![modAMk k (d k), modAMk k (b k), modAMk k (c k), modAMk k (u k)] : Fin 4 → ModA k) i := by
  change (aeval ![modAMk k (d k), modAMk k (b k), modAMk k (c k), modAMk k (u k)]) (X i) = _
  simp

theorem residualToModA_comp_modAToResidual :
    (residualToModA k).comp (modAToResidual k) = AlgHom.id k (ModA k) := by
  apply Ideal.Quotient.algHom_ext
  apply DeterminantRing.hom_ext (k := k) (S := ModA k)
  all_goals
    change residualToModA k (modAToResidual k (modAMk k _)) = modAMk k _
    simp

theorem modAToResidual_comp_residualToModA :
    (modAToResidual k).comp (residualToModA k) = AlgHom.id k (ResidualRing k) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change modAToResidual k (residualToModA k (rX k i)) = rX k i
  fin_cases i <;> simp

/-- Setting `a=0` gives the domain presentation `k[d,b,c,u]/(bd+1)`. -/
def modAEquivResidual : ModA k ≃ₐ[k] ResidualRing k :=
  AlgEquiv.ofAlgHom (modAToResidual k) (residualToModA k)
    (modAToResidual_comp_residualToModA k) (residualToModA_comp_modAToResidual k)

section Domain
variable [IsDomain k] [UniqueFactorizationMonoid k]

omit [UniqueFactorizationMonoid k] in
theorem residualRelation_irreducible : Irreducible (residualRelation k) := by
  simpa [residualRelation, mul_comm] using
    MvPolynomial.irreducible_mul_X_add (X (0 : Fin 4) : MvPolynomial (Fin 4) k)
      1 1 (X_ne_zero 0) (by simp) (by simp) isRelPrime_one_right

instance residualIdeal_isPrime : (residualIdeal k).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (residualRelation_irreducible k).prime

instance residualRing_isDomain : IsDomain (ResidualRing k) := inferInstance

instance modA_isDomain : IsDomain (ModA k) :=
  Function.Injective.isDomain (modAEquivResidual k).toRingHom (modAEquivResidual k).injective

end Domain

end

end StableCoordinate.DeterminantPrimeA

namespace StableCoordinate.DeterminantRing

variable (k : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]

/-- The first coordinate of the determinant hypersurface is a prime element. -/
theorem a_prime : Prime (a k) := by
  have ha : a k ≠ 0 := Obstruction.cX_ne_zero k 0
  apply (Ideal.span_singleton_prime ha).mp
  exact (Ideal.Quotient.isDomain_iff_prime (DeterminantPrimeA.aIdeal k)).mp
    (DeterminantPrimeA.modA_isDomain k)

end StableCoordinate.DeterminantRing

end OAI
end
end

section
section
namespace OAI

/-!
# Explicit affine charts for the determinant ring

These are the `a`- and `d`-localizations in Section 5, not the bundle charts
in Section 4. The coefficient algebra has independent variables `a,d,u`.
-/

namespace StableCoordinate.DeterminantRing

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev BaseAway (i : Fin 3) := Localization.Away (X i : Base k)
abbrev Chart (i : Fin 3) := Polynomial (BaseAway k i)
abbrev AwayA := Localization.Away (a k)
abbrev AwayD := Localization.Away (d k)

noncomputable def chartVariable (i j : Fin 3) : Chart k i :=
  Polynomial.C (algebraMap (Base k) (BaseAway k i) (X j))
noncomputable def chartInverse (i : Fin 3) : Chart k i :=
  Polynomial.C (IsLocalization.Away.invSelf (X i : Base k))

@[simp] theorem chartVariable_mul_inverse (i : Fin 3) :
    chartVariable k i i * chartInverse k i = 1 := by
  rw [chartVariable, chartInverse, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

theorem chartVariable_isUnit (i : Fin 3) : IsUnit (chartVariable k i i) :=
  isUnit_iff_exists_inv.mpr ⟨chartInverse k i, chartVariable_mul_inverse k i⟩

noncomputable def chartMapA : C k →ₐ[k] Chart k 0 :=
  lift (chartVariable k 0 0) (chartVariable k 0 1) Polynomial.X
    (chartInverse k 0 * (1 + Polynomial.X * chartVariable k 0 1))
    (chartVariable k 0 2) (by
      calc
        _ = (chartVariable k 0 0 * chartInverse k 0) *
            (1 + Polynomial.X * chartVariable k 0 1) -
            Polynomial.X * chartVariable k 0 1 := by ring
        _ = 1 := by rw [chartVariable_mul_inverse]; ring)

@[simp] theorem chartMapA_a : chartMapA k (a k) = chartVariable k 0 0 := by
  simp [chartMapA]
@[simp] theorem chartMapA_d : chartMapA k (d k) = chartVariable k 0 1 := by
  simp [chartMapA]
@[simp] theorem chartMapA_b : chartMapA k (b k) = Polynomial.X := by
  simp [chartMapA]
@[simp] theorem chartMapA_c : chartMapA k (c k) =
    chartInverse k 0 * (1 + Polynomial.X * chartVariable k 0 1) := by
  simp [chartMapA]
@[simp] theorem chartMapA_u : chartMapA k (u k) = chartVariable k 0 2 := by
  simp [chartMapA]

noncomputable def toChartA : AwayA k →ₐ[k] Chart k 0 :=
  IsLocalization.Away.liftAlgHom (a k)
    (show IsUnit (chartMapA k (a k)) by rw [chartMapA_a]; exact chartVariable_isUnit k 0)

@[simp] theorem toChartA_algebraMap (r : C k) :
    toChartA k (algebraMap (C k) (AwayA k) r) = chartMapA k r := by
  simp [toChartA, IsLocalization.Away.liftAlgHom_apply]

noncomputable def baseToAwayA : Base k →ₐ[k] AwayA k :=
  (Algebra.algHom k (C k) (AwayA k)).comp baseMap

@[simp] theorem baseToAwayA_X0 : baseToAwayA k (X 0) =
    algebraMap (C k) (AwayA k) (a k) := by simp [baseToAwayA, Algebra.algHom]
@[simp] theorem baseToAwayA_X1 : baseToAwayA k (X 1) =
    algebraMap (C k) (AwayA k) (d k) := by simp [baseToAwayA, Algebra.algHom]
@[simp] theorem baseToAwayA_X2 : baseToAwayA k (X 2) =
    algebraMap (C k) (AwayA k) (u k) := by simp [baseToAwayA, Algebra.algHom]

noncomputable def coefficientFromChartA : BaseAway k 0 →ₐ[k] AwayA k :=
  IsLocalization.Away.liftAlgHom (X 0 : Base k)
    (show IsUnit (baseToAwayA k (X 0)) by
      rw [baseToAwayA_X0]
      exact IsLocalization.Away.algebraMap_isUnit (a k))

@[simp] theorem coefficientFromChartA_algebraMap (r : Base k) :
    coefficientFromChartA k (algebraMap (Base k) (BaseAway k 0) r) = baseToAwayA k r := by
  simp [coefficientFromChartA, IsLocalization.Away.liftAlgHom_apply]

noncomputable def fromChartA : Chart k 0 →ₐ[k] AwayA k :=
  Polynomial.aevalTower (coefficientFromChartA k) (algebraMap (C k) (AwayA k) (b k))

@[simp] theorem fromChartA_X : fromChartA k Polynomial.X =
    algebraMap (C k) (AwayA k) (b k) := by simp [fromChartA]
@[simp] theorem fromChartA_C (r : BaseAway k 0) :
    fromChartA k (Polynomial.C r) = coefficientFromChartA k r := by simp [fromChartA]
@[simp] theorem fromChartA_variable (i : Fin 3) :
    fromChartA k (chartVariable k 0 i) = baseToAwayA k (X i) := by
  simp [chartVariable]

private theorem map_invSelf_eq {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] (r : R) [IsLocalization.Away r S] (f : S →+* T) (y : T)
    (hy : f (algebraMap R S r) * y = 1) :
    f (IsLocalization.Away.invSelf r) = y := by
  apply ((IsLocalization.Away.algebraMap_isUnit r).map f).mul_left_cancel
  rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, hy]

@[simp] theorem fromChartA_inverse :
    fromChartA k (chartInverse k 0) = IsLocalization.Away.invSelf (a k) := by
  rw [chartInverse, fromChartA_C]
  apply map_invSelf_eq (X 0 : Base k) (coefficientFromChartA k).toRingHom
  change coefficientFromChartA k (algebraMap (Base k) (BaseAway k 0) (X 0)) *
    IsLocalization.Away.invSelf (a k) = 1
  simp

@[simp] theorem toChartA_inverse :
    toChartA k (IsLocalization.Away.invSelf (a k)) = chartInverse k 0 := by
  apply map_invSelf_eq (a k) (toChartA k).toRingHom
  change toChartA k (algebraMap (C k) (AwayA k) (a k)) * chartInverse k 0 = 1
  simp

theorem localized_c : algebraMap (C k) (AwayA k) (c k) =
    IsLocalization.Away.invSelf (a k) *
      (1 + algebraMap (C k) (AwayA k) (b k) * algebraMap (C k) (AwayA k) (d k)) := by
  apply (IsLocalization.Away.algebraMap_isUnit (a k)).mul_left_cancel
  rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  have h := congrArg (algebraMap (C k) (AwayA k)) (determinant_relation k)
  simp only [map_sub, map_mul, map_one] at h
  linear_combination h

theorem fromChartA_comp_toChartA :
    (fromChartA k).comp (toChartA k) = AlgHom.id k (AwayA k) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (a k))
  apply hom_ext <;> simp [Algebra.algHom, localized_c]

theorem toChartA_comp_fromChartA :
    (toChartA k).comp (fromChartA k) = AlgHom.id k (Chart k 0) := by
  apply Polynomial.algHom_ext'
  · apply IsLocalization.algHom_ext (Submonoid.powers (X 0 : Base k))
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [Algebra.algHom, chartVariable]
  · simp

/-- The actual algebra equivalence `C[a⁻¹] ≃ k[a,a⁻¹,d,u][b]`. -/
noncomputable def chartEquivA : AwayA k ≃ₐ[k] Chart k 0 :=
  AlgEquiv.ofAlgHom (toChartA k) (fromChartA k)
    (toChartA_comp_fromChartA k) (fromChartA_comp_toChartA k)

noncomputable def chartMapD : C k →ₐ[k] Chart k 1 :=
  lift (chartVariable k 1 0) (chartVariable k 1 1)
    (chartInverse k 1 * (chartVariable k 1 0 * Polynomial.X - 1))
    Polynomial.X (chartVariable k 1 2) (by
      calc
        _ = chartVariable k 1 0 * Polynomial.X -
            (chartVariable k 1 1 * chartInverse k 1) *
            (chartVariable k 1 0 * Polynomial.X - 1) := by ring
        _ = 1 := by rw [chartVariable_mul_inverse]; ring)

@[simp] theorem chartMapD_a : chartMapD k (a k) = chartVariable k 1 0 := by
  simp [chartMapD]
@[simp] theorem chartMapD_d : chartMapD k (d k) = chartVariable k 1 1 := by
  simp [chartMapD]
@[simp] theorem chartMapD_b : chartMapD k (b k) =
    chartInverse k 1 * (chartVariable k 1 0 * Polynomial.X - 1) := by
  simp [chartMapD]
@[simp] theorem chartMapD_c : chartMapD k (c k) = Polynomial.X := by
  simp [chartMapD]
@[simp] theorem chartMapD_u : chartMapD k (u k) = chartVariable k 1 2 := by
  simp [chartMapD]

noncomputable def toChartD : AwayD k →ₐ[k] Chart k 1 :=
  IsLocalization.Away.liftAlgHom (d k)
    (show IsUnit (chartMapD k (d k)) by rw [chartMapD_d]; exact chartVariable_isUnit k 1)

@[simp] theorem toChartD_algebraMap (r : C k) :
    toChartD k (algebraMap (C k) (AwayD k) r) = chartMapD k r := by
  simp [toChartD, IsLocalization.Away.liftAlgHom_apply]

noncomputable def baseToAwayD : Base k →ₐ[k] AwayD k :=
  (Algebra.algHom k (C k) (AwayD k)).comp baseMap

@[simp] theorem baseToAwayD_X0 : baseToAwayD k (X 0) =
    algebraMap (C k) (AwayD k) (a k) := by simp [baseToAwayD, Algebra.algHom]
@[simp] theorem baseToAwayD_X1 : baseToAwayD k (X 1) =
    algebraMap (C k) (AwayD k) (d k) := by simp [baseToAwayD, Algebra.algHom]
@[simp] theorem baseToAwayD_X2 : baseToAwayD k (X 2) =
    algebraMap (C k) (AwayD k) (u k) := by simp [baseToAwayD, Algebra.algHom]

noncomputable def coefficientFromChartD : BaseAway k 1 →ₐ[k] AwayD k :=
  IsLocalization.Away.liftAlgHom (X 1 : Base k)
    (show IsUnit (baseToAwayD k (X 1)) by
      rw [baseToAwayD_X1]
      exact IsLocalization.Away.algebraMap_isUnit (d k))

@[simp] theorem coefficientFromChartD_algebraMap (r : Base k) :
    coefficientFromChartD k (algebraMap (Base k) (BaseAway k 1) r) = baseToAwayD k r := by
  simp [coefficientFromChartD, IsLocalization.Away.liftAlgHom_apply]

noncomputable def fromChartD : Chart k 1 →ₐ[k] AwayD k :=
  Polynomial.aevalTower (coefficientFromChartD k) (algebraMap (C k) (AwayD k) (c k))

@[simp] theorem fromChartD_X : fromChartD k Polynomial.X =
    algebraMap (C k) (AwayD k) (c k) := by simp [fromChartD]
@[simp] theorem fromChartD_C (r : BaseAway k 1) :
    fromChartD k (Polynomial.C r) = coefficientFromChartD k r := by simp [fromChartD]
@[simp] theorem fromChartD_variable (i : Fin 3) :
    fromChartD k (chartVariable k 1 i) = baseToAwayD k (X i) := by
  simp [chartVariable]

@[simp] theorem fromChartD_inverse :
    fromChartD k (chartInverse k 1) = IsLocalization.Away.invSelf (d k) := by
  rw [chartInverse, fromChartD_C]
  apply map_invSelf_eq (X 1 : Base k) (coefficientFromChartD k).toRingHom
  change coefficientFromChartD k (algebraMap (Base k) (BaseAway k 1) (X 1)) *
    IsLocalization.Away.invSelf (d k) = 1
  simp

@[simp] theorem toChartD_inverse :
    toChartD k (IsLocalization.Away.invSelf (d k)) = chartInverse k 1 := by
  apply map_invSelf_eq (d k) (toChartD k).toRingHom
  change toChartD k (algebraMap (C k) (AwayD k) (d k)) * chartInverse k 1 = 1
  simp

theorem localized_b : algebraMap (C k) (AwayD k) (b k) =
    IsLocalization.Away.invSelf (d k) *
      (algebraMap (C k) (AwayD k) (a k) * algebraMap (C k) (AwayD k) (c k) - 1) := by
  apply (IsLocalization.Away.algebraMap_isUnit (d k)).mul_left_cancel
  rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  have h := congrArg (algebraMap (C k) (AwayD k)) (determinant_relation k)
  simp only [map_sub, map_mul, map_one] at h
  linear_combination -h

theorem fromChartD_comp_toChartD :
    (fromChartD k).comp (toChartD k) = AlgHom.id k (AwayD k) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (d k))
  apply hom_ext <;> simp [Algebra.algHom, localized_b]

theorem toChartD_comp_fromChartD :
    (toChartD k).comp (fromChartD k) = AlgHom.id k (Chart k 1) := by
  apply Polynomial.algHom_ext'
  · apply IsLocalization.algHom_ext (Submonoid.powers (X 1 : Base k))
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [Algebra.algHom, chartVariable]
  · simp

/-- The actual algebra equivalence `C[d⁻¹] ≃ k[a,d,d⁻¹,u][c]`. -/
noncomputable def chartEquivD : AwayD k ≃ₐ[k] Chart k 1 :=
  AlgEquiv.ofAlgHom (toChartD k) (fromChartD k)
    (toChartD_comp_fromChartD k) (fromChartD_comp_toChartD k)

theorem chartMapA_comp_baseMap :
    (chartMapA k).comp baseMap =
      (Polynomial.CAlgHom : BaseAway k 0 →ₐ[k] Chart k 0).comp
        (Algebra.algHom k (Base k) (BaseAway k 0)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [baseMap, chartVariable, Algebra.algHom]

theorem chartMapD_comp_baseMap :
    (chartMapD k).comp baseMap =
      (Polynomial.CAlgHom : BaseAway k 1 →ₐ[k] Chart k 1).comp
        (Algebra.algHom k (Base k) (BaseAway k 1)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [baseMap, chartVariable, Algebra.algHom]

@[simp] theorem chartMapA_baseMap (r : Base k) :
    chartMapA k (baseMap r) = Polynomial.C (algebraMap (Base k) (BaseAway k 0) r) := by
  exact AlgHom.congr_fun (chartMapA_comp_baseMap k) r

@[simp] theorem chartMapD_baseMap (r : Base k) :
    chartMapD k (baseMap r) = Polynomial.C (algebraMap (Base k) (BaseAway k 1) r) := by
  exact AlgHom.congr_fun (chartMapD_comp_baseMap k) r

/-- Algebraic independence of `a,d,u` in the determinant quotient. -/
theorem baseMap_injective [IsDomain k] : Function.Injective (baseMap (k := k)) := by
  intro r s h
  have h' := congrArg (chartMapA k) h
  simp only [chartMapA_baseMap] at h'
  apply IsLocalization.injective (BaseAway k 0)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero (0 : Fin 3)))
  exact Polynomial.C_injective h'

noncomputable instance coefficientAlgebraA : Algebra (BaseAway k 0) (AwayA k) :=
  (coefficientFromChartA k).toRingHom.toAlgebra
noncomputable instance coefficientAlgebraD : Algebra (BaseAway k 1) (AwayD k) :=
  (coefficientFromChartD k).toRingHom.toAlgebra

instance coefficientScalarTowerA : IsScalarTower k (BaseAway k 0) (AwayA k) :=
  IsScalarTower.of_algHom (coefficientFromChartA k)
instance coefficientScalarTowerD : IsScalarTower k (BaseAway k 1) (AwayD k) :=
  IsScalarTower.of_algHom (coefficientFromChartD k)

set_option synthInstance.maxHeartbeats 400000 in
instance baseCoefficientScalarTowerA : IsScalarTower (Base k) (BaseAway k 0) (AwayA k) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap (Base k) (AwayA k) r =
    coefficientFromChartA k (algebraMap (Base k) (BaseAway k 0) r)
  rw [coefficientFromChartA_algebraMap]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
instance baseCoefficientScalarTowerD : IsScalarTower (Base k) (BaseAway k 1) (AwayD k) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap (Base k) (AwayD k) r =
    coefficientFromChartD k (algebraMap (Base k) (BaseAway k 1) r)
  rw [coefficientFromChartD_algebraMap]
  rfl

/-- Chart injectivity follows from the domain property, not an assumed chart inclusion. -/
theorem chartMapA_injective [IsDomain k] [IsDomain (C k)] :
    Function.Injective (chartMapA k) := by
  have ha : a k ≠ 0 := by
    intro h
    apply MvPolynomial.X_ne_zero (0 : Fin 3) (R := k)
    apply baseMap_injective k
    simpa using h
  intro r s h
  apply IsLocalization.injective (AwayA k) (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  apply (chartEquivA k).injective
  change toChartA k _ = toChartA k _
  simpa using h

/-- Chart injectivity follows from the domain property, not an assumed chart inclusion. -/
theorem chartMapD_injective [IsDomain k] [IsDomain (C k)] :
    Function.Injective (chartMapD k) := by
  have hd : d k ≠ 0 := by
    intro h
    apply MvPolynomial.X_ne_zero (1 : Fin 3) (R := k)
    apply baseMap_injective k
    simpa using h
  intro r s h
  apply IsLocalization.injective (AwayD k) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  apply (chartEquivD k).injective
  change toChartD k _ = toChartD k _
  simpa using h

end StableCoordinate.DeterminantRing

end OAI
end
end

section
section
namespace OAI

/-!
# Unique factorization in the determinant ring

The prime element `a` has a localization which is a polynomial algebra over a
localization of a polynomial algebra.  Nagata's prime-element criterion then
proves unique factorization in the actual determinant quotient.
-/

namespace StableCoordinate.DeterminantRing

variable (k : Type*) [CommRing k] [IsNoetherianRing k]

variable [IsDomain k] [UniqueFactorizationMonoid k]

instance C_isNoetherianRing : IsNoetherianRing (C k) := inferInstance

noncomputable instance C_uniqueFactorizationMonoid : UniqueFactorizationMonoid (C k) := by
  apply (UniqueFactorizationMonoid.iff_localizationAway_of_prime (a_prime k)).mpr
  exact (chartEquivA k).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

end StableCoordinate.DeterminantRing

namespace StableCoordinate.Obstruction

variable (k : Type*) [CommRing k] [IsNoetherianRing k]

instance C_isNoetherianRing : IsNoetherianRing (C k) := inferInstance

variable [IsDomain k] [UniqueFactorizationMonoid k]

/-- The canonical obstruction presentation is definitionally the determinant ring. -/
noncomputable instance C_uniqueFactorizationMonoid : UniqueFactorizationMonoid (C k) :=
  DeterminantRing.C_uniqueFactorizationMonoid k

end StableCoordinate.Obstruction

end OAI
end
end

section
section
namespace OAI

/-!
# Uniqueness of normalized polynomial lifts of determinant frames

The bundle in the source is described by `a*c - b*d = 1`, with base
coordinates `a*b`, `d*c`, and `d*b`.  This file proves directly in rings
that two frames over the same base differ by a unit.  Consequently two
polynomial families over a reduced ring, having the same base and the
same specialization at the zero parameter, agree.  In the action-lift
argument this is the algebraic group-law normalization step; the
existence of a lifted polynomial family is a separate obligation.
-/

namespace StableCoordinate
namespace FrameLift

/-- A frame for the rank-one bundle underlying the determinant presentation. -/
structure Frame (R : Type*) [CommRing R] where
  a : R
  d : R
  b : R
  c : R
  determinant : a * c - b * d = 1

variable {R S : Type*} [CommRing R] [CommRing S]

@[ext]
theorem Frame.ext {F G : Frame R}
    (ha : F.a = G.a) (hd : F.d = G.d) (hb : F.b = G.b) (hc : F.c = G.c) :
    F = G := by cases F; cases G; simp_all

/-- Extend each coordinate of a frame by a ring homomorphism. -/
def Frame.map (f : R →+* S) (F : Frame R) : Frame S where
  a := f F.a
  d := f F.d
  b := f F.b
  c := f F.c
  determinant := by simpa only [← map_mul, ← map_sub, map_one] using congrArg f F.determinant

/-- Equality of the three quadric base coordinates. -/
def SameBase (F G : Frame R) : Prop :=
  F.a * F.b = G.a * G.b ∧ F.d * F.c = G.d * G.c ∧ F.d * F.b = G.d * G.b

/-- Concrete scalar comparing two frames over the same base. -/
def comparison (F G : Frame R) : R := F.c * G.a - F.b * G.d

theorem sameBase_symm {F G : Frame R} (h : SameBase F G) : SameBase G F :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem comparison_a {F G : Frame R} (h : SameBase F G) :
    comparison F G * F.a = G.a := by
  dsimp [comparison]
  linear_combination G.a * F.determinant + G.a * h.2.2 - G.d * h.1

theorem comparison_d {F G : Frame R} (h : SameBase F G) :
    comparison F G * F.d = G.d := by
  dsimp [comparison]
  linear_combination G.a * h.2.1 + G.d * G.determinant - G.d * h.2.2

theorem comparison_b {F G : Frame R} (h : SameBase F G) :
    comparison G F * F.b = G.b := by
  dsimp [comparison]
  linear_combination G.c * h.1 + G.b * G.determinant - G.b * h.2.2

theorem comparison_c {F G : Frame R} (h : SameBase F G) :
    comparison G F * F.c = G.c := by
  dsimp [comparison]
  linear_combination G.c * F.determinant + G.c * h.2.2 - G.b * h.2.1

/-- The two comparison scalars are inverse units, without any domain hypothesis. -/
theorem comparison_mul_reverse {F G : Frame R} (h : SameBase F G) :
    comparison F G * comparison G F = 1 := by
  calc
    comparison F G * comparison G F =
        comparison F G * comparison G F * (F.a * F.c - F.b * F.d) := by
      rw [F.determinant, mul_one]
    _ = (comparison F G * F.a) * (comparison G F * F.c) -
        (comparison G F * F.b) * (comparison F G * F.d) := by ring
    _ = 1 := by
      rw [comparison_a h, comparison_c h, comparison_b h, comparison_d h, G.determinant]

/-- The unique unit changing one frame into the other. -/
def comparisonUnit {F G : Frame R} (h : SameBase F G) : Rˣ where
  val := comparison F G
  inv := comparison G F
  val_inv := comparison_mul_reverse h
  inv_val := comparison_mul_reverse (sameBase_symm h)

@[simp]
theorem comparison_self (F : Frame R) : comparison F F = 1 := by
  simpa only [comparison, mul_comm F.c F.a] using F.determinant

@[simp]
theorem comparison_map (f : R →+* S) (F G : Frame R) :
    comparison (F.map f) (G.map f) = f (comparison F G) := by
  simp only [comparison, Frame.map, map_sub, map_mul]

/-- Comparison scalar one forces equality of the entire frame. -/
theorem eq_of_comparison_eq_one {F G : Frame R} (h : SameBase F G)
    (hq : comparison F G = 1) : F = G := by
  have hrev : comparison G F = 1 := by
    simpa only [hq, one_mul] using comparison_mul_reverse h
  apply Frame.ext
  · simpa only [hq, one_mul] using comparison_a h
  · simpa only [hq, one_mul] using comparison_d h
  · simpa only [hrev, one_mul] using comparison_b h
  · simpa only [hrev, one_mul] using comparison_c h

end FrameLift
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Lifting a quadric point to a determinant-one frame over a GCD domain

This is an algebraic substitute for the local trivialization step in the
additive-action lift.  It constructs a frame, rather than assuming a line
bundle is trivial.  After pullback to the factorial ring of the determinant-one
quadric, it can be applied over that ring's polynomial extension.
-/

noncomputable section

namespace StableCoordinate.QuadricFactorization

variable {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]

/-- Every point of `xy=z(z+1)` over a GCD domain with nonzero `x` admits a
factorization by a determinant-one matrix.  No Bezout-domain assumption is used. -/
theorem exists_frame_of_ne_zero (x y z : R) (hx : x ≠ 0)
    (h : x * y = z * (z + 1)) :
    ∃ a d b c : R,
      a * b = x ∧ d * b = z ∧ d * c = y ∧ a * c = z + 1 ∧
        a * c - b * d = 1 := by
  rcases (inferInstance : IsGCDMonoid R) with ⟨hGCD⟩
  let := hGCD
  obtain ⟨a, d, hxa, hzd, had⟩ := extract_gcd x z
  let b := gcd x z
  have hb : b ≠ 0 := by
    intro hb
    exact hx (by simpa [b, hb] using hxa)
  have ha : a ≠ 0 := by
    intro ha
    exact hx (by simpa [ha] using hxa)
  have hrel : IsRelPrime a d := gcd_isUnit_iff_isRelPrime.mp had
  have hcancel : a * y = d * (z + 1) := by
    apply mul_left_cancel₀ hb
    calc
      b * (a * y) = x * y := by rw [hxa]; simp [b, mul_assoc]
      _ = z * (z + 1) := h
      _ = b * (d * (z + 1)) := by rw [hzd]; simp [b, mul_assoc]
  have hadvd : a ∣ d * (z + 1) := ⟨y, hcancel.symm⟩
  obtain ⟨c, hc⟩ := hrel.dvd_of_dvd_mul_left hadvd
  have hy : d * c = y := by
    apply mul_left_cancel₀ ha
    calc
      a * (d * c) = d * (a * c) := by ring
      _ = d * (z + 1) := by rw [← hc]
      _ = a * y := hcancel.symm
  refine ⟨a, d, b, c, ?_, ?_, hy, hc.symm, ?_⟩
  · simpa [b, mul_comm] using hxa.symm
  · simpa [b, mul_comm] using hzd.symm
  · rw [← hc, ← hzd]
    ring

/-- The zero-`x` cases are elementary, so a determinant frame exists without
any nonvanishing assumption on the given quadric point. -/
theorem exists_frame (x y z : R) (h : x * y = z * (z + 1)) :
    ∃ a d b c : R,
      a * b = x ∧ d * b = z ∧ d * c = y ∧ a * c = z + 1 ∧
        a * c - b * d = 1 := by
  by_cases hx : x = 0
  · have hz : z = 0 ∨ z + 1 = 0 := mul_eq_zero.mp (by rw [← h, hx, zero_mul])
    rcases hz with hz | hz
    · refine ⟨1, y, 0, 1, ?_⟩
      simp [hx, hz]
    · have hz' : z = -1 := eq_neg_of_add_eq_zero_left hz
      refine ⟨0, 1, -1, y, ?_⟩
      simp [hx, hz']
  · exact exists_frame_of_ne_zero x y z hx h

/-- Existence in the canonical frame type used by the action-lift construction. -/
theorem exists_frameAbove (x y z : R) (h : x * y = z * (z + 1)) :
    ∃ F : FrameLift.Frame R,
      F.a * F.b = x ∧ F.d * F.c = y ∧ F.d * F.b = z := by
  obtain ⟨a, d, b, c, hx, hz, hy, _, hdet⟩ := exists_frame x y z h
  exact ⟨⟨a, d, b, c, hdet⟩, hx, hy, hz⟩

/-- A choice of determinant-one frame above a quadric point. -/
def frameAbove (x y z : R) (h : x * y = z * (z + 1)) : FrameLift.Frame R :=
  (exists_frameAbove x y z h).choose

@[simp]
theorem frameAbove_ab (x y z : R) (h : x * y = z * (z + 1)) :
    (frameAbove x y z h).a * (frameAbove x y z h).b = x :=
  (exists_frameAbove x y z h).choose_spec.1

@[simp]
theorem frameAbove_dc (x y z : R) (h : x * y = z * (z + 1)) :
    (frameAbove x y z h).d * (frameAbove x y z h).c = y :=
  (exists_frameAbove x y z h).choose_spec.2.1

@[simp]
theorem frameAbove_db (x y z : R) (h : x * y = z * (z + 1)) :
    (frameAbove x y z h).d * (frameAbove x y z h).b = z :=
  (exists_frameAbove x y z h).choose_spec.2.2

end StableCoordinate.QuadricFactorization

end

end OAI
end
end

section
section
namespace OAI

/-!
# Algebra of the two charts of the determinant bundle

This module formalizes the quadric-to-determinant-ring map in Section 4 of the source.
All variables are independent before taking the displayed principal-ideal quotient.
The chosen sections over `D(z+1)` and `D(z)` prove the base map injective without
assuming that the quadric ring is a domain.
-/

noncomputable section

namespace StableCoordinate.BundleCharts

open MvPolynomial

variable (K : Type*) [CommRing K]

/-- Defining ideal of the quadric with independent coordinates `(x,y,z,u)`. -/
def quadricIdeal : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {X 0 * X 1 - X 2 * (X 2 + 1)}

/-- Coordinate ring of the quadric times the affine `u`-line. -/
abbrev QuadricRing := MvPolynomial (Fin 4) K ⧸ quadricIdeal K

/-- Defining ideal of the determinant-one ring with coordinates `(a,d,b,c,u)`. -/
def determinantIdeal : Ideal (MvPolynomial (Fin 5) K) :=
  Ideal.span {X 0 * X 3 - X 2 * X 1 - 1}

/-- Coordinate ring of `SL₂ × A¹`, in the source's coordinate order. -/
abbrev DeterminantRing := MvPolynomial (Fin 5) K ⧸ determinantIdeal K

/-- The four quotient generators `(x,y,z,u)`. -/
def qgen (i : Fin 4) : QuadricRing K := Ideal.Quotient.mk _ (X i)

/-- The five quotient generators `(a,d,b,c,u)`. -/
def dgen (i : Fin 5) : DeterminantRing K := Ideal.Quotient.mk _ (X i)

theorem quadric_relation : qgen K 0 * qgen K 1 = qgen K 2 * (qgen K 2 + 1) := by
  apply sub_eq_zero.mp
  have h : Ideal.Quotient.mk (quadricIdeal K)
      (X 0 * X 1 - X 2 * (X 2 + 1) : MvPolynomial (Fin 4) K) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_sub, map_mul, map_add, map_one, qgen] using h

theorem determinant_relation : dgen K 0 * dgen K 3 - dgen K 2 * dgen K 1 = 1 := by
  apply sub_eq_zero.mp
  have h : Ideal.Quotient.mk (determinantIdeal K)
      (X 0 * X 3 - X 2 * X 1 - 1 : MvPolynomial (Fin 5) K) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_sub, map_mul, map_one, dgen] using h

/-- The map of polynomial rings underlying `x=ab, y=dc, z=db, u=u`. -/
def basePolynomialMap : MvPolynomial (Fin 4) K →ₐ[K] DeterminantRing K :=
  MvPolynomial.aeval ![dgen K 0 * dgen K 2, dgen K 1 * dgen K 3,
    dgen K 1 * dgen K 2, dgen K 4]

theorem quadricIdeal_le_ker_basePolynomialMap :
    quadricIdeal K ≤ RingHom.ker (basePolynomialMap K).toRingHom := by
  rw [quadricIdeal, Ideal.span_singleton_le_iff_mem]
  change basePolynomialMap K (X 0 * X 1 - X 2 * (X 2 + 1)) = 0
  simp only [basePolynomialMap, map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h := determinant_relation K
  linear_combination (dgen K 1 * dgen K 2) * h

/-- The source's quadric-to-determinant-ring map. -/
def baseMap : QuadricRing K →ₐ[K] DeterminantRing K :=
  Ideal.Quotient.liftₐ (quadricIdeal K) (basePolynomialMap K)
    (fun _ h => quadricIdeal_le_ker_basePolynomialMap K h)

@[simp] theorem baseMap_qgen (i : Fin 4) :
    baseMap K (qgen K i) =
      ![dgen K 0 * dgen K 2, dgen K 1 * dgen K 3,
        dgen K 1 * dgen K 2, dgen K 4] i := by
  change basePolynomialMap K (X i) = _
  simp [basePolynomialMap]

/-- The base chart `D(z+1)`. -/
abbrev ChartA := Localization.Away (qgen K 2 + 1)

/-- The base chart `D(z)`. -/
abbrev ChartD := Localization.Away (qgen K 2)

/-- Base-chart coordinate functions. -/
def agen (i : Fin 4) : ChartA K := algebraMap (QuadricRing K) _ (qgen K i)

/-- Base-chart coordinate functions. -/
def zgen (i : Fin 4) : ChartD K := algebraMap (QuadricRing K) _ (qgen K i)

/-- Inverse of `z+1` on the first chart. -/
def ainv : ChartA K := IsLocalization.Away.invSelf (qgen K 2 + 1)

/-- Inverse of `z` on the second chart. -/
def zinv : ChartD K := IsLocalization.Away.invSelf (qgen K 2)

theorem agen_relation : agen K 0 * agen K 1 = agen K 2 * (agen K 2 + 1) := by
  simpa only [map_mul, map_add, map_one, agen] using
    congrArg (algebraMap (QuadricRing K) (ChartA K)) (quadric_relation K)

theorem zgen_relation : zgen K 0 * zgen K 1 = zgen K 2 * (zgen K 2 + 1) := by
  simpa only [map_mul, map_add, map_one, zgen] using
    congrArg (algebraMap (QuadricRing K) (ChartD K)) (quadric_relation K)

@[simp] theorem agen_mul_ainv : (agen K 2 + 1) * ainv K = 1 := by
  simpa only [agen, ainv, map_add, map_one] using
    IsLocalization.Away.mul_invSelf (qgen K 2 + 1) (S := ChartA K)

@[simp] theorem zgen_mul_zinv : zgen K 2 * zinv K = 1 := by
  exact IsLocalization.Away.mul_invSelf (qgen K 2) (S := ChartD K)

/-- The section with `a=1` over `D(z+1)`, expressed on polynomial generators. -/
def sectionAPolynomialMap : MvPolynomial (Fin 5) K →ₐ[K] ChartA K :=
  MvPolynomial.aeval ![1, agen K 1 * ainv K, agen K 0, agen K 2 + 1, agen K 3]

/-- The section with `d=1` over `D(z)`, expressed on polynomial generators. -/
def sectionDPolynomialMap : MvPolynomial (Fin 5) K →ₐ[K] ChartD K :=
  MvPolynomial.aeval ![zgen K 0 * zinv K, 1, zgen K 2, zgen K 1, zgen K 3]

theorem determinantIdeal_le_ker_sectionAPolynomialMap :
    determinantIdeal K ≤ RingHom.ker (sectionAPolynomialMap K).toRingHom := by
  rw [determinantIdeal, Ideal.span_singleton_le_iff_mem]
  change sectionAPolynomialMap K (X 0 * X 3 - X 2 * X 1 - 1) = 0
  simp only [sectionAPolynomialMap, map_mul, map_sub, map_one,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hr := agen_relation K
  have hi := agen_mul_ainv K
  linear_combination -(ainv K) * hr - (agen K 2) * hi

theorem determinantIdeal_le_ker_sectionDPolynomialMap :
    determinantIdeal K ≤ RingHom.ker (sectionDPolynomialMap K).toRingHom := by
  rw [determinantIdeal, Ideal.span_singleton_le_iff_mem]
  change sectionDPolynomialMap K (X 0 * X 3 - X 2 * X 1 - 1) = 0
  simp only [sectionDPolynomialMap, map_mul, map_sub, map_one,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hr := zgen_relation K
  have hi := zgen_mul_zinv K
  linear_combination (zinv K) * hr + (zgen K 2 + 1) * hi

/-- Restriction to the section `a=1` of the determinant bundle on the first base chart. -/
def sectionA : DeterminantRing K →ₐ[K] ChartA K :=
  Ideal.Quotient.liftₐ (determinantIdeal K) (sectionAPolynomialMap K)
    (fun _ h => determinantIdeal_le_ker_sectionAPolynomialMap K h)

/-- Restriction to the section `d=1` of the determinant bundle on the second base chart. -/
def sectionD : DeterminantRing K →ₐ[K] ChartD K :=
  Ideal.Quotient.liftₐ (determinantIdeal K) (sectionDPolynomialMap K)
    (fun _ h => determinantIdeal_le_ker_sectionDPolynomialMap K h)

@[simp] theorem sectionA_dgen (i : Fin 5) :
    sectionA K (dgen K i) =
      ![1, agen K 1 * ainv K, agen K 0, agen K 2 + 1, agen K 3] i := by
  change sectionAPolynomialMap K (X i) = _
  simp [sectionAPolynomialMap]

@[simp] theorem sectionD_dgen (i : Fin 5) :
    sectionD K (dgen K i) =
      ![zgen K 0 * zinv K, 1, zgen K 2, zgen K 1, zgen K 3] i := by
  change sectionDPolynomialMap K (X i) = _
  simp [sectionDPolynomialMap]

theorem sectionA_y :
    (agen K 1 * ainv K) * (agen K 2 + 1) = agen K 1 := by
  linear_combination (agen K 1) * (agen_mul_ainv K)

theorem sectionA_z : (agen K 1 * ainv K) * agen K 0 = agen K 2 := by
  linear_combination (ainv K) * (agen_relation K) + (agen K 2) * (agen_mul_ainv K)

theorem sectionD_x : (zgen K 0 * zinv K) * zgen K 2 = zgen K 0 := by
  linear_combination (zgen K 0) * (zgen_mul_zinv K)

/-- The first local section splits the base map after localization. -/
theorem sectionA_comp_baseMap :
    (sectionA K).comp (baseMap K) = IsScalarTower.toAlgHom K (QuadricRing K) (ChartA K) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change sectionA K (baseMap K (qgen K i)) = agen K i
  fin_cases i <;> simp [sectionA_y, sectionA_z]

/-- The second local section splits the base map after localization. -/
theorem sectionD_comp_baseMap :
    (sectionD K).comp (baseMap K) = IsScalarTower.toAlgHom K (QuadricRing K) (ChartD K) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change sectionD K (baseMap K (qgen K i)) = zgen K i
  fin_cases i <;> simp [sectionD_x]

@[simp] theorem sectionA_baseMap (p : QuadricRing K) :
    sectionA K (baseMap K p) = algebraMap (QuadricRing K) (ChartA K) p :=
  AlgHom.congr_fun (sectionA_comp_baseMap K) p

@[simp] theorem sectionD_baseMap (p : QuadricRing K) :
    sectionD K (baseMap K p) = algebraMap (QuadricRing K) (ChartD K) p :=
  AlgHom.congr_fun (sectionD_comp_baseMap K) p

/-- The two principal opens cover the base: vanishing on both localizations forces zero.
This argument works over an arbitrary commutative coefficient ring, without a domain assumption. -/
theorem eq_zero_of_chartA_eq_zero_of_chartD_eq_zero (p : QuadricRing K)
    (hA : algebraMap (QuadricRing K) (ChartA K) p = 0)
    (hD : algebraMap (QuadricRing K) (ChartD K) p = 0) : p = 0 := by
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq
    (x := qgen K 2 + 1) (S := ChartA K) (a := p) (b := 0) (by simpa only [map_zero] using hA)
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq
    (x := qgen K 2) (S := ChartD K) (a := p) (b := 0) (by simpa only [map_zero] using hD)
  simp only [mul_zero] at hn hm
  have hcop : IsCoprime (qgen K 2 + 1) (qgen K 2) :=
    IsCoprime.add_one_left_of_dvd (dvd_refl _)
  obtain ⟨s, t, hst⟩ := hcop.pow (m := n) (n := m)
  calc
    p = (s * (qgen K 2 + 1) ^ n + t * qgen K 2 ^ m) * p := by rw [hst, one_mul]
    _ = s * ((qgen K 2 + 1) ^ n * p) + t * (qgen K 2 ^ m * p) := by ring
    _ = 0 := by rw [hn, hm]; ring

/-- The base map has zero kernel, proved using the two explicit local sections. -/
theorem baseMap_eq_zero (p : QuadricRing K) (hp : baseMap K p = 0) : p = 0 := by
  apply eq_zero_of_chartA_eq_zero_of_chartD_eq_zero K p
  · simpa only [sectionA_baseMap, map_zero] using congrArg (sectionA K) hp
  · simpa only [sectionD_baseMap, map_zero] using congrArg (sectionD K) hp

/-- The quadric-to-determinant-ring map of Section 4 is injective. -/
theorem baseMap_injective : Function.Injective (baseMap K) := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply baseMap_eq_zero K
  simp only [map_sub, hpq, sub_self]

end StableCoordinate.BundleCharts

end

end OAI
end
end

section
section
namespace OAI

/-!
# Actual determinant-quotient maps from frames

A determinant frame in a commutative `k`-algebra, together with an image of
`u`, gives an actual algebra homomorphism from the exact source ring
`k[a,d,b,c,u]/(ac-bd-1)`.  This is the quotient-map construction needed when a
normalized polynomial frame is turned into a lifted additive action.
-/

noncomputable section

namespace StableCoordinate.FrameLift

open MvPolynomial

variable {k S T : Type*} [CommRing k] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

/-- Evaluation on the five independent determinant-presentation variables. -/
def Frame.polynomialMap (F : Frame S) (u : S) : Obstruction.P k 5 →ₐ[k] S :=
  MvPolynomial.aeval ![F.a, F.d, F.b, F.c, u]

/-- Every determinant frame satisfies the exact source relation. -/
theorem Frame.polynomialMap_relation (F : Frame S) (u : S) :
    F.polynomialMap (k := k) u (Obstruction.determinantRelation k) = 0 := by
  simpa [Frame.polynomialMap, Obstruction.determinantRelation] using
    sub_eq_zero.mpr F.determinant

/-- The determinant relation generates an ideal in the kernel of evaluation. -/
theorem Frame.ideal_le_ker_polynomialMap (F : Frame S) (u : S) :
    Obstruction.idealC k ≤ RingHom.ker (F.polynomialMap (k := k) u).toRingHom := by
  rw [Obstruction.idealC, Ideal.span_singleton_le_iff_mem]
  exact F.polynomialMap_relation u

/-- The actual map out of the source determinant quotient induced by a frame.
The image of the fifth coordinate `u` is arbitrary and independently specified. -/
def Frame.quotientMap (F : Frame S) (u : S) : Obstruction.C k →ₐ[k] S :=
  Ideal.Quotient.liftₐ (Obstruction.idealC k) (F.polynomialMap u)
    (fun _ hp => F.ideal_le_ker_polynomialMap u hp)

@[simp] theorem Frame.quotientMap_cX (F : Frame S) (u : S) (i : Fin 5) :
    F.quotientMap (k := k) u (Obstruction.cX k i) = ![F.a, F.d, F.b, F.c, u] i := by
  change F.polynomialMap u (X i) = _
  simp [Frame.polynomialMap]

@[simp] theorem Frame.quotientMap_a (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 0) = F.a := by simp

@[simp] theorem Frame.quotientMap_d (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 1) = F.d := by simp

@[simp] theorem Frame.quotientMap_b (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 2) = F.b := by simp

@[simp] theorem Frame.quotientMap_c (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 3) = F.c := by simp

@[simp] theorem Frame.quotientMap_u (F : Frame S) (u : S) :
    F.quotientMap (k := k) u (Obstruction.cX k 4) = u := by simp

/-- Maps from the concrete determinant quotient are determined by all five
coordinate images. -/
theorem determinant_algHom_ext {φ ψ : Obstruction.C k →ₐ[k] S}
    (h : ∀ i : Fin 5, φ (Obstruction.cX k i) = ψ (Obstruction.cX k i)) : φ = ψ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact h

/-- The canonical determinant frame in the exact quotient. -/
def sourceFrame (k : Type*) [CommRing k] : Frame (Obstruction.C k) where
  a := Obstruction.cX k 0
  d := Obstruction.cX k 1
  b := Obstruction.cX k 2
  c := Obstruction.cX k 3
  determinant := sub_eq_zero.mp (Obstruction.c_relation k)

/-- Each algebra map gives its frame of coordinate images. -/
def frameOfHom (φ : Obstruction.C k →ₐ[k] S) : Frame S :=
  (sourceFrame k).map φ.toRingHom

@[simp] theorem frameOfHom_a (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).a = φ (Obstruction.cX k 0) := rfl
@[simp] theorem frameOfHom_d (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).d = φ (Obstruction.cX k 1) := rfl
@[simp] theorem frameOfHom_b (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).b = φ (Obstruction.cX k 2) := rfl
@[simp] theorem frameOfHom_c (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).c = φ (Obstruction.cX k 3) := rfl

@[simp] theorem quotientMap_sourceFrame :
    (sourceFrame k).quotientMap (Obstruction.cX k 4) = AlgHom.id k (Obstruction.C k) := by
  apply determinant_algHom_ext
  intro i
  fin_cases i <;> simp [sourceFrame]

/-- Naturality of the quotient-map construction under a target algebra map. -/
theorem Frame.quotientMap_natural (F : Frame S) (u : S) (φ : S →ₐ[k] T) :
    φ.comp (F.quotientMap u) = (F.map φ.toRingHom).quotientMap (φ u) := by
  apply determinant_algHom_ext
  intro i
  fin_cases i <;> simp [Frame.map]

@[simp] theorem quotientMap_frameOfHom (φ : Obstruction.C k →ₐ[k] S) :
    (frameOfHom φ).quotientMap (φ (Obstruction.cX k 4)) = φ := by
  apply determinant_algHom_ext
  intro i
  fin_cases i <;> simp

/-- Algebra maps from the quadric quotient are determined by its four generators. -/
theorem quadric_algHom_ext {φ ψ : Obstruction.B k →ₐ[k] S}
    (h : ∀ i : Fin 4, φ (Obstruction.bX k i) = ψ (Obstruction.bX k i)) : φ = ψ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  exact h

/-- The existing bundle base map with the canonical source quotient aliases. -/
def sourceBaseMap (k : Type*) [CommRing k] : Obstruction.B k →ₐ[k] Obstruction.C k :=
  BundleCharts.baseMap k

/-- The already-constructed base map, expressed in the canonical source names. -/
@[simp] theorem baseMap_bX (i : Fin 4) :
    sourceBaseMap k (Obstruction.bX k i) =
      ![Obstruction.cX k 0 * Obstruction.cX k 2,
        Obstruction.cX k 1 * Obstruction.cX k 3,
        Obstruction.cX k 1 * Obstruction.cX k 2, Obstruction.cX k 4] i :=
  BundleCharts.baseMap_qgen k i

/-- A frame lying over the four images of a base map gives an actual extension
of that base map to the determinant quotient. -/
theorem Frame.quotientMap_comp_baseMap (F : Frame S) (u : S)
    (φ : Obstruction.B k →ₐ[k] S)
    (hx : F.a * F.b = φ (Obstruction.bX k 0))
    (hy : F.d * F.c = φ (Obstruction.bX k 1))
    (hz : F.d * F.b = φ (Obstruction.bX k 2))
    (hu : u = φ (Obstruction.bX k 3)) :
    (F.quotientMap u).comp (sourceBaseMap k) = φ := by
  apply quadric_algHom_ext
  intro i
  fin_cases i
  · simpa [AlgHom.comp_apply, baseMap_bX] using hx
  · simpa [AlgHom.comp_apply, baseMap_bX] using hy
  · simpa [AlgHom.comp_apply, baseMap_bX] using hz
  · simpa [AlgHom.comp_apply, baseMap_bX] using hu

end StableCoordinate.FrameLift

end

end OAI
end
end

section
section
namespace OAI

/-!
# Normalizing a polynomial determinant frame

A choice of trivialization gives a frame above the desired quadric base, but
its specialization need not be the prescribed initial frame.  A constant unit
rescaling corrects it.  This construction needs no domain or reducedness
hypothesis; those hypotheses enter only the separate uniqueness theorem.
-/

namespace StableCoordinate.FrameLift

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Fiber scaling: the positive-weight column is multiplied by a unit and the
negative-weight row by its inverse. -/
def Frame.scale (F : Frame R) (u : Rˣ) : Frame R where
  a := (u : R) * F.a
  d := (u : R) * F.d
  b := (↑u⁻¹ : R) * F.b
  c := (↑u⁻¹ : R) * F.c
  determinant := by
    calc
      ((u : R) * F.a) * ((↑u⁻¹ : R) * F.c) -
          ((↑u⁻¹ : R) * F.b) * ((u : R) * F.d) =
          ((u : R) * (↑u⁻¹ : R)) * (F.a * F.c - F.b * F.d) := by ring
      _ = 1 := by simp [F.determinant]

@[simp]
theorem Frame.scale_one (F : Frame R) : F.scale 1 = F := by
  apply Frame.ext <;> simp [Frame.scale]

@[simp]
theorem Frame.scale_mul (F : Frame R) (u v : Rˣ) :
    (F.scale u).scale v = F.scale (v * u) := by
  apply Frame.ext <;> simp [Frame.scale, mul_assoc, mul_left_comm, mul_comm]

/-- Scaling acts within a fiber of the map to the quadric. -/
theorem Frame.scale_sameBase (F : Frame R) (u : Rˣ) : SameBase (F.scale u) F := by
  dsimp [SameBase, Frame.scale]
  constructor
  · calc
      ((u : R) * F.a) * ((↑u⁻¹ : R) * F.b) =
          ((u : R) * (↑u⁻¹ : R)) * (F.a * F.b) := by ring
      _ = F.a * F.b := by simp
  constructor
  · calc
      ((u : R) * F.d) * ((↑u⁻¹ : R) * F.c) =
          ((u : R) * (↑u⁻¹ : R)) * (F.d * F.c) := by ring
      _ = F.d * F.c := by simp
  · calc
      ((u : R) * F.d) * ((↑u⁻¹ : R) * F.b) =
          ((u : R) * (↑u⁻¹ : R)) * (F.d * F.b) := by ring
      _ = F.d * F.b := by simp

@[simp]
theorem Frame.map_scale (F : Frame R) (u : Rˣ) (f : R →+* S) :
    (F.scale u).map f = (F.map f).scale (Units.map f.toMonoidHom u) := by
  apply Frame.ext <;> simp [Frame.scale, Frame.map]

/-- The comparison unit sends the first frame exactly to the second. -/
theorem scale_comparison {F G : Frame R} (h : SameBase F G) :
    F.scale (comparisonUnit h) = G := by
  apply Frame.ext
  · exact comparison_a h
  · exact comparison_d h
  · exact comparison_b h
  · exact comparison_c h

/-- Transitivity of equality of the three base coordinates. -/
theorem sameBase_trans {F G H : Frame R} (hFG : SameBase F G) (hGH : SameBase G H) :
    SameBase F H :=
  ⟨hFG.1.trans hGH.1, hFG.2.1.trans hGH.2.1, hFG.2.2.trans hGH.2.2⟩

section Polynomial

open MvPolynomial

variable {σ : Type*}

/-- Correct an arbitrary polynomial lift to the prescribed initial frame by a
constant, invertible fiber scaling. -/
noncomputable def normalizeFrame (F : Frame (MvPolynomial σ R)) (G : Frame R)
    (h : SameBase (F.map constantCoeff) G) : Frame (MvPolynomial σ R) :=
  F.scale (Units.map C.toMonoidHom (comparisonUnit h))

/-- The normalized polynomial lift has exactly the specified initial frame. -/
@[simp]
theorem normalizeFrame_at_zero (F : Frame (MvPolynomial σ R)) (G : Frame R)
    (h : SameBase (F.map constantCoeff) G) :
    (normalizeFrame F G h).map constantCoeff = G := by
  rw [normalizeFrame, Frame.map_scale]
  have hu : Units.map constantCoeff.toMonoidHom
      (Units.map (C : R →+* MvPolynomial σ R).toMonoidHom (comparisonUnit h)) =
      comparisonUnit h := by
    apply Units.ext
    simp
  rw [hu, scale_comparison h]

end Polynomial

end StableCoordinate.FrameLift

end OAI
end
end

section
section
namespace OAI

/-!
# Fiber scaling of normalized polynomial determinant frames

A normalized polynomial lift over the quadric is automatically equivariant for
fiber scaling.  The proof compares the scaled and coefficientwise-transformed
frames over the Laurent coefficient ring; both have the same base and the same
zero-parameter frame.  Unit rigidity gives equality.  No linearity assumption
on the chosen lift is smuggled into the statement.
-/

noncomputable section
namespace StableCoordinate.FrameLift

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp] theorem Frame.map_map (F : Frame R) (f : R →+* S)
    {T : Type*} [CommRing T] (g : S →+* T) :
    (F.map f).map g = F.map (g.comp f) := by
  ext <;> rfl

/-- Fiber scaling does not alter any of the three base coordinates. -/
theorem sameBase_scale (F : Frame R) (q : Rˣ) : SameBase F (F.scale q) := by
  have hm (x y : R) : (↑q * x) * (↑q⁻¹ * y) = x * y := by
    calc
      (↑q * x) * (↑q⁻¹ * y) = (↑q * ↑q⁻¹) * (x * y) := by ring
      _ = x * y := by simp
  exact ⟨(hm _ _).symm, (hm _ _).symm, (hm _ _).symm⟩

/-- Univariate version of normalized-polynomial-frame uniqueness, allowing
any reduced coefficient ring, in particular a Laurent parameter extension. -/
theorem normalized_univariate_unique [IsReduced R] {F G : Frame R[X]}
    (h : SameBase F G)
    (hzero : F.map Polynomial.constantCoeff = G.map Polynomial.constantCoeff) :
    F = G := by
  have hu : IsUnit (comparison F G) := (comparisonUnit h).isUnit
  have hp : comparison F G = C ((comparison F G).coeff 0) := by
    ext n
    by_cases hn : n = 0
    · subst n; simp
    · rw [coeff_C, ite_eq_right hn]
      exact isNilpotent_iff_eq_zero.mp
        ((Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hu).2 n hn)
  have heval : (comparison F G).coeff 0 = 1 := by
    change Polynomial.constantCoeff (comparison F G) = 1
    rw [← comparison_map, hzero, comparison_self]
  apply eq_of_comparison_eq_one h
  simpa only [heval, C_1] using hp

/-- Coefficientwise ring maps commute with specialization of a polynomial
family of determinant frames. -/
theorem Frame.map_polynomial_constantCoeff (F : Frame R[X]) (f : R →+* S) :
    (F.map (Polynomial.mapRingHom f)).map Polynomial.constantCoeff =
      (F.map Polynomial.constantCoeff).map f := by
  ext <;> simp [Frame.map, Polynomial.constantCoeff, Polynomial.coeff_map]

/-- Fiber equivariance follows from normalization and equality of the base
coordinates alone.  For the source, `S` is the Laurent extension of `R`, `ι`
is the constant inclusion, `ρ` is fiber scaling, and `q` is its parameter. -/
theorem normalized_frame_scaling [IsReduced S]
    (F : Frame R[X]) (F₀ : Frame R) (ρ ι : R →+* S) (q : Sˣ)
    (hnormal : F.map Polynomial.constantCoeff = F₀)
    (hzero : F₀.map ρ = (F₀.map ι).scale q)
    (hbase : SameBase (F.map (Polynomial.mapRingHom ρ))
      (F.map (Polynomial.mapRingHom ι))) :
    F.map (Polynomial.mapRingHom ρ) =
      (F.map (Polynomial.mapRingHom ι)).scale (Units.map (Polynomial.C : S →+* S[X]).toMonoidHom q) := by
  apply normalized_univariate_unique
  · exact sameBase_trans hbase (sameBase_scale _ _)
  · rw [Frame.map_polynomial_constantCoeff, hnormal, hzero, Frame.map_scale,
      Frame.map_polynomial_constantCoeff, hnormal]
    congr 1
    ext
    simp

/-- If the base coordinate polynomials come from a fixed subring, two coefficient
homomorphisms agreeing on that subring produce frames over the same base. -/
theorem sameBase_map_of_base_polynomials
    {B : Type*} [CommRing B] (F : Frame R[X]) (j : B →+* R)
    (ρ ι : R →+* S) (hbase : ρ.comp j = ι.comp j)
    (x y z : B[X])
    (hx : F.a * F.b = x.map j)
    (hy : F.d * F.c = y.map j)
    (hz : F.d * F.b = z.map j) :
    SameBase (F.map (Polynomial.mapRingHom ρ))
      (F.map (Polynomial.mapRingHom ι)) := by
  have hm (p : B[X]) : (p.map j).map ρ = (p.map j).map ι := by
    rw [Polynomial.map_map, Polynomial.map_map, hbase]
  change (F.a.map ρ) * (F.b.map ρ) = (F.a.map ι) * (F.b.map ι) ∧
    (F.d.map ρ) * (F.c.map ρ) = (F.d.map ι) * (F.c.map ι) ∧
    (F.d.map ρ) * (F.b.map ρ) = (F.d.map ι) * (F.b.map ι)
  simpa only [← Polynomial.map_mul, hx, hy, hz] using
    And.intro (hm x) (And.intro (hm y) (hm z))

/-- Version ready for an algebraic-action lift: the base coordinate
polynomials have been constructed in the base ring, whose scaling is trivial. -/
theorem normalized_frame_scaling_of_base [IsReduced S]
    {B : Type*} [CommRing B] (F : Frame R[X]) (F₀ : Frame R)
    (j : B →+* R) (ρ ι : R →+* S) (q : Sˣ)
    (hbase : ρ.comp j = ι.comp j)
    (x y z : B[X])
    (hx : F.a * F.b = x.map j)
    (hy : F.d * F.c = y.map j)
    (hz : F.d * F.b = z.map j)
    (hnormal : F.map Polynomial.constantCoeff = F₀)
    (hzero : F₀.map ρ = (F₀.map ι).scale q) :
    F.map (Polynomial.mapRingHom ρ) =
      (F.map (Polynomial.mapRingHom ι)).scale
        (Units.map (Polynomial.C : S →+* S[X]).toMonoidHom q) :=
  normalized_frame_scaling F F₀ ρ ι q hnormal hzero
    (sameBase_map_of_base_polynomials F j ρ ι hbase x y z hx hy hz)

/-- The exact coefficient equations implied by frame-scaling equivariance.
The case `n=1` is the infinitesimal fiber-weight preservation statement. -/
theorem coefficient_scaling (F : Frame R[X]) (ρ ι : R →+* S) (q : Sˣ)
    (h : F.map (Polynomial.mapRingHom ρ) =
      (F.map (Polynomial.mapRingHom ι)).scale
        (Units.map (Polynomial.C : S →+* S[X]).toMonoidHom q)) (n : ℕ) :
    ρ (F.a.coeff n) = ↑q * ι (F.a.coeff n) ∧
    ρ (F.d.coeff n) = ↑q * ι (F.d.coeff n) ∧
    ρ (F.b.coeff n) = ↑q⁻¹ * ι (F.b.coeff n) ∧
    ρ (F.c.coeff n) = ↑q⁻¹ * ι (F.c.coeff n) := by
  have ha := congrArg (fun G : Frame S[X] => G.a.coeff n) h
  have hd := congrArg (fun G : Frame S[X] => G.d.coeff n) h
  have hb := congrArg (fun G : Frame S[X] => G.b.coeff n) h
  have hc := congrArg (fun G : Frame S[X] => G.c.coeff n) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Frame.map, Frame.scale] using ha
  · simpa [Frame.map, Frame.scale] using hd
  · simpa [Frame.map, Frame.scale] using hb
  · simpa [Frame.map, Frame.scale] using hc

end StableCoordinate.FrameLift

end

end OAI
end
end

section
section
namespace OAI

/-!
# Ordinary-polynomial adapters for normalized determinant lifts

The additive-coaction interface uses ordinary and iterated `Polynomial`, while
multivariate frames are convenient for the underlying unit rigidity argument.
These adapters give the same normalization and uniqueness directly for the
coaction parameter type, without changing variables through an equivalence.
-/

namespace StableCoordinate.FrameLift

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Normalize an ordinary-polynomial frame to a prescribed initial frame. -/
noncomputable def normalizePolynomialFrame (F : Frame (Polynomial R)) (G : Frame R)
    (h : SameBase (F.map Polynomial.constantCoeff) G) : Frame (Polynomial R) :=
  F.scale (Units.map Polynomial.C.toMonoidHom (comparisonUnit h))

/-- Ordinary-polynomial normalization does not change the base-coordinate family. -/
theorem normalizePolynomialFrame_sameBase (F : Frame (Polynomial R)) (G : Frame R)
    (h : SameBase (F.map Polynomial.constantCoeff) G) :
    SameBase (normalizePolynomialFrame F G h) F :=
  F.scale_sameBase _

/-- The normalized ordinary-polynomial frame starts at exactly the chosen frame. -/
@[simp]
theorem normalizePolynomialFrame_at_zero (F : Frame (Polynomial R)) (G : Frame R)
    (h : SameBase (F.map Polynomial.constantCoeff) G) :
    (normalizePolynomialFrame F G h).map Polynomial.constantCoeff = G := by
  rw [normalizePolynomialFrame, Frame.map_scale]
  have hu : Units.map Polynomial.constantCoeff.toMonoidHom
      (Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom (comparisonUnit h)) =
      comparisonUnit h := by
    apply Units.ext
    simp
  rw [hu, scale_comparison h]

end StableCoordinate.FrameLift

end OAI
end
end

section
section
namespace OAI

/-!
# Differentiating polynomial additive actions

This file supplies the algebraic additive-action to locally nilpotent derivation
interface used when the line-bundle lift is restricted to its punctured total
space.  The action law is an equality of bivariate polynomials, not a merely
pointwise identity.  No reducedness or characteristic-zero hypothesis is needed
for the forward implication.
-/

noncomputable section

namespace StableCoordinate.CoactionLND

open Polynomial

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- A polynomial additive-group action on an affine algebra, in contravariant
form. In `coassoc`, the outer polynomial variable is the second parameter and
the inner variable is the first parameter. -/
structure PolynomialAdditiveAction where
  toAlgHom : A →ₐ[k] A[X]
  identity : ∀ a, (toAlgHom a).coeff 0 = a
  coassoc : ∀ a,
    (toAlgHom a).map toAlgHom.toRingHom =
      taylor (X : A[X]) ((toAlgHom a).map (C : A →+* A[X]))

variable {k A}

/-- Hasse derivatives commute with coefficient homomorphisms. -/
lemma hasseDeriv_map {B : Type*} [CommRing B] (f : A →+* B)
    (p : A[X]) (n : ℕ) :
    hasseDeriv n (p.map f) = (hasseDeriv n p).map f := by
  ext j
  simp only [hasseDeriv_coeff, coeff_map, map_mul, map_natCast]

/-- Reading the outer coefficient of the universal translate gives a Hasse
 derivative in the inner variable. -/
lemma coeff_universal_translate (p : A[X]) (n : ℕ) :
    (taylor (X : A[X]) (p.map (C : A →+* A[X]))).coeff n =
      hasseDeriv n p := by
  rw [taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]

namespace PolynomialAdditiveAction

variable (α : PolynomialAdditiveAction k A)

/-- The coefficient of the action parameter is its infinitesimal derivation. -/
def derivation : Derivation k A A where
  toFun a := (α.toAlgHom a).coeff 1
  map_add' a b := by simp
  map_smul' r a := by simp
  map_one_eq_zero' := by simp [coeff_one]
  leibniz' a b := by
    change (α.toAlgHom (a * b)).coeff 1 = a • (α.toAlgHom b).coeff 1 + b • (α.toAlgHom a).coeff 1
    simp only [map_mul, mul_coeff_one, α.identity, smul_eq_mul]
    ring

@[simp] theorem derivation_apply (a : A) :
    α.derivation a = (α.toAlgHom a).coeff 1 := rfl

/-- Coassociativity written coefficientwise. -/
theorem action_coeff (a : A) (n : ℕ) :
    α.toAlgHom ((α.toAlgHom a).coeff n) = hasseDeriv n (α.toAlgHom a) := by
  simpa only [coeff_map, coeff_universal_translate, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    congrArg (fun p : A[X][X] => p.coeff n) (α.coassoc a)

/-- The infinitesimal action advances action coefficients by one index. -/
theorem derivation_coeff (a : A) (n : ℕ) :
    α.derivation ((α.toAlgHom a).coeff n) =
      (n + 1) • (α.toAlgHom a).coeff (n + 1) := by
  rw [derivation_apply, α.action_coeff, hasseDeriv_coeff]
  simp [Nat.add_comm, Nat.choose_succ_self_right, nsmul_eq_mul]

/-- The iterates are factorial multiples of action coefficients. -/
theorem iterate_derivation (a : A) (n : ℕ) :
    (α.derivation : A → A)^[n] a = n.factorial • (α.toAlgHom a).coeff n := by
  induction n with
  | zero => simp [α.identity]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, α.derivation_coeff,
      smul_smul, Nat.factorial_succ]
    rw [Nat.mul_comm]

/-- An algebraic additive action differentiates to a locally nilpotent
 derivation; its action polynomial gives an explicit nilpotence bound. -/
theorem iterate_derivation_eq_zero (a : A) :
    (α.derivation : A → A)^[(α.toAlgHom a).natDegree + 1] a = 0 := by
  rw [α.iterate_derivation, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    smul_zero]

/-- Pointwise local nilpotence in the common interface used by the project. -/
theorem locallyNilpotent : ∀ a, ∃ n : ℕ, (α.derivation : A → A)^[n] a = 0 :=
  fun a => ⟨_, α.iterate_derivation_eq_zero a⟩

/-- Equivariance of additive actions differentiates to equivariance of their
 derivations.  In particular, a lifted action differentiates to an extension
 of the original derivation. -/
theorem derivation_naturality {B : Type*} [CommRing B] [Algebra k B]
    (β : PolynomialAdditiveAction k B) (f : A →ₐ[k] B)
    (hf : ∀ a, β.toAlgHom (f a) = (α.toAlgHom a).map f.toRingHom) (a : A) :
    β.derivation (f a) = f (α.derivation a) := by
  simp only [derivation_apply, hf, coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

end PolynomialAdditiveAction

end StableCoordinate.CoactionLND

end

end OAI
end
end

section
section
namespace OAI

/-!
# Constructing the normalized polynomial lift on the determinant ring

For every actual polynomial additive action on the exact quadric ring `B`,
this file constructs a polynomial family of algebra maps on the exact
`C = k[a,d,b,c,u]/(ac-bd-1)`.  Its restriction is the given action on `B`,
and its parameter-zero specialization is the identity on all of `C`.

Existence uses the proved UFD structure on `C[T]`, the concrete gcd frame
factorization, and normalization by a constant comparison unit.  No line
bundle, arbitrary frame, or lift-existence premise is assumed.  The additive
group law for this normalized family is proved separately by frame uniqueness.
-/

noncomputable section

namespace StableCoordinate.NormalizedDeterminantLift

open Obstruction FrameLift CoactionLND
open Polynomial

variable {k : Type*} [Field k]

/-- Pull the base action back along the actual quadric-to-determinant-ring map. -/
def pulledBase (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    Obstruction.B k →ₐ[k] Polynomial (Obstruction.C k) :=
  (Polynomial.mapAlgHom (sourceBaseMap k)).comp α.toAlgHom

@[simp] theorem pulledBase_apply (α : PolynomialAdditiveAction k (Obstruction.B k))
    (b : Obstruction.B k) :
    pulledBase α b = (α.toAlgHom b).map (sourceBaseMap k).toRingHom := rfl

@[simp] theorem pulledBase_at_zero (α : PolynomialAdditiveAction k (Obstruction.B k))
    (b : Obstruction.B k) :
    Polynomial.constantCoeff (pulledBase α b) = sourceBaseMap k b := by
  change (pulledBase α b).coeff 0 = _
  rw [pulledBase_apply, Polynomial.coeff_map, α.identity]
  rfl

/-- The polynomial base coordinates satisfy the quadric equation identically. -/
theorem pulledBase_relation (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    pulledBase α (bX k 0) * pulledBase α (bX k 1) =
      pulledBase α (bX k 2) * (pulledBase α (bX k 2) + 1) := by
  simpa only [map_mul, map_add, map_one] using
    congrArg (pulledBase α) (sub_eq_zero.mp (b_relation k))

/-- A genuine polynomial determinant frame exists by unique factorization. -/
def rawFrame (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    Frame (Polynomial (Obstruction.C k)) :=
  QuadricFactorization.frameAbove (pulledBase α (bX k 0))
    (pulledBase α (bX k 1)) (pulledBase α (bX k 2)) (pulledBase_relation α)

@[simp] theorem rawFrame_ab (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (rawFrame α).a * (rawFrame α).b = pulledBase α (bX k 0) :=
  QuadricFactorization.frameAbove_ab _ _ _ _

@[simp] theorem rawFrame_dc (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (rawFrame α).d * (rawFrame α).c = pulledBase α (bX k 1) :=
  QuadricFactorization.frameAbove_dc _ _ _ _

@[simp] theorem rawFrame_db (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (rawFrame α).d * (rawFrame α).b = pulledBase α (bX k 2) :=
  QuadricFactorization.frameAbove_db _ _ _ _

/-- At parameter zero the raw frame and the original frame have the same base. -/
theorem rawFrame_at_zero_sameBase (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    SameBase ((rawFrame α).map Polynomial.constantCoeff) (sourceFrame k) := by
  constructor
  · change Polynomial.constantCoeff (rawFrame α).a *
      Polynomial.constantCoeff (rawFrame α).b = cX k 0 * cX k 2
    rw [← map_mul, rawFrame_ab, pulledBase_at_zero]
    simp
  constructor
  · change Polynomial.constantCoeff (rawFrame α).d *
      Polynomial.constantCoeff (rawFrame α).c = cX k 1 * cX k 3
    rw [← map_mul, rawFrame_dc, pulledBase_at_zero]
    simp
  · change Polynomial.constantCoeff (rawFrame α).d *
      Polynomial.constantCoeff (rawFrame α).b = cX k 1 * cX k 2
    rw [← map_mul, rawFrame_db, pulledBase_at_zero]
    simp

/-- The chosen polynomial frame has exactly the original frame at parameter zero. -/
def normalizedFrame (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    Frame (Polynomial (Obstruction.C k)) :=
  normalizePolynomialFrame (rawFrame α) (sourceFrame k) (rawFrame_at_zero_sameBase α)

theorem normalizedFrame_sameBase (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    SameBase (normalizedFrame α) (rawFrame α) :=
  normalizePolynomialFrame_sameBase _ _ _

@[simp] theorem normalizedFrame_at_zero (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (normalizedFrame α).map Polynomial.constantCoeff = sourceFrame k :=
  normalizePolynomialFrame_at_zero _ _ _

@[simp] theorem normalizedFrame_ab (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (normalizedFrame α).a * (normalizedFrame α).b = pulledBase α (bX k 0) :=
  (normalizedFrame_sameBase α).1.trans (rawFrame_ab α)

@[simp] theorem normalizedFrame_dc (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (normalizedFrame α).d * (normalizedFrame α).c = pulledBase α (bX k 1) :=
  (normalizedFrame_sameBase α).2.1.trans (rawFrame_dc α)

@[simp] theorem normalizedFrame_db (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (normalizedFrame α).d * (normalizedFrame α).b = pulledBase α (bX k 2) :=
  (normalizedFrame_sameBase α).2.2.trans (rawFrame_db α)

/-- The actual normalized polynomial-family homomorphism on the determinant ring.
The independent `u` coordinate is lifted through the same base action. -/
def liftHom (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    Obstruction.C k →ₐ[k] Polynomial (Obstruction.C k) :=
  (normalizedFrame α).quotientMap (pulledBase α (bX k 3))

/-- The family restricts to the original base action on the whole base algebra. -/
theorem liftHom_comp_baseMap (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    (liftHom α).comp (sourceBaseMap k) = pulledBase α :=
  Frame.quotientMap_comp_baseMap _ _ _ (normalizedFrame_ab α)
    (normalizedFrame_dc α) (normalizedFrame_db α) rfl

/-- Pointwise form of the exact base-extension identity. -/
theorem liftHom_baseMap (α : PolynomialAdditiveAction k (Obstruction.B k))
    (b : Obstruction.B k) :
    liftHom α (sourceBaseMap k b) = (α.toAlgHom b).map (sourceBaseMap k).toRingHom :=
  AlgHom.congr_fun (liftHom_comp_baseMap α) b

/-- Zero-parameter specialization, bundled as a coefficient-algebra homomorphism. -/
def atZero : Polynomial (Obstruction.C k) →ₐ[k] Obstruction.C k where
  toRingHom := Polynomial.constantCoeff
  commutes' r := by simp

/-- The normalization is an equality of actual algebra maps, not just of points. -/
theorem atZero_comp_liftHom (α : PolynomialAdditiveAction k (Obstruction.B k)) :
    atZero.comp (liftHom α) = AlgHom.id k (Obstruction.C k) := by
  unfold liftHom
  rw [(normalizedFrame α).quotientMap_natural (pulledBase α (bX k 3)) (atZero (k := k))]
  change ((normalizedFrame α).map Polynomial.constantCoeff).quotientMap
    (Polynomial.constantCoeff (pulledBase α (bX k 3))) = _
  rw [normalizedFrame_at_zero, pulledBase_at_zero]
  simp

/-- The lifted polynomial family is normalized on every element of `C`. -/
@[simp] theorem liftHom_identity (α : PolynomialAdditiveAction k (Obstruction.B k))
    (c : Obstruction.C k) : (liftHom α c).coeff 0 = c :=
  AlgHom.congr_fun (atZero_comp_liftHom α) c

end StableCoordinate.NormalizedDeterminantLift

end

end OAI
end
end

section
section
namespace OAI

/-!
# Coassociativity on the image of an equivariant base algebra

An arbitrary polynomial family extending a genuine additive action on a base
algebra already satisfies the action law on that base image.  This lemma is
used before the determinant-frame uniqueness argument: it supplies equality
of the three base products of the two candidate composite frames.
-/

noncomputable section

namespace StableCoordinate.CoactionLND

open Polynomial

variable {k B A : Type*} [CommRing k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra k A]

/-- Universal Taylor translation commutes with change of coefficient ring. -/
theorem universal_translate_map (p : B[X]) (i : B →+* A) :
    (taylor (X : B[X]) (p.map (C : B →+* B[X]))).map (mapRingHom i) =
      taylor (X : A[X]) ((p.map i).map (C : A →+* A[X])) := by
  rw [map_taylor]
  have hX : mapRingHom i (X : B[X]) = (X : A[X]) := map_X i
  rw [hX]
  congr 1
  rw [map_map, map_map]
  congr 1
  apply RingHom.ext
  intro b
  simp

/-- Coassociativity transfers to the image of the base under any polynomial
family extending an actual base action.  No group law or normalization for
`β` is assumed. -/
theorem coassoc_on_image_of_extension
    (α : PolynomialAdditiveAction k B) (β : A →ₐ[k] A[X]) (i : B →ₐ[k] A)
    (hβ : ∀ b, β (i b) = (α.toAlgHom b).map i.toRingHom) (b : B) :
    (β (i b)).map β.toRingHom =
      taylor (X : A[X]) ((β (i b)).map (C : A →+* A[X])) := by
  have hmaps : β.toRingHom.comp i.toRingHom =
      (mapRingHom i.toRingHom).comp α.toAlgHom.toRingHom := by
    apply RingHom.ext
    intro b
    exact hβ b
  calc
    (β (i b)).map β.toRingHom =
        ((α.toAlgHom b).map i.toRingHom).map β.toRingHom := by rw [hβ]
    _ = ((α.toAlgHom b).map α.toAlgHom.toRingHom).map (mapRingHom i.toRingHom) := by
      rw [map_map, map_map, hmaps]
    _ = (taylor (X : B[X]) ((α.toAlgHom b).map (C : B →+* B[X]))).map
        (mapRingHom i.toRingHom) := by rw [α.coassoc]
    _ = taylor (X : A[X]) (((α.toAlgHom b).map i.toRingHom).map
        (C : A →+* A[X])) := universal_translate_map _ _
    _ = taylor (X : A[X]) ((β (i b)).map (C : A →+* A[X])) := by rw [hβ]

end StableCoordinate.CoactionLND

end

end OAI
end
end

section
section
namespace OAI

/-!
# Coassociativity of normalized determinant-frame lifts

A polynomial algebra map with the identity specialization has the additive
group law on all four frame entries as soon as it has that law on the three
quadric products.  This is proved as an equality of two-parameter polynomial
frames, not by evaluating at field-valued parameters.
-/

noncomputable section

namespace StableCoordinate
namespace FrameLift

open Polynomial

variable {R : Type*} [CommRing R]

/-- The iterated polynomial substitution in an additive coaction. -/
def iterateHom (β : R →+* R[X]) : R →+* R[X][X] :=
  (Polynomial.mapRingHom β).comp β

/-- Substitute the sum of the two independent action parameters. -/
def addParameterHom (β : R →+* R[X]) : R →+* R[X][X] :=
  (Polynomial.taylorAlgHom (X : R[X])).toRingHom.comp
    ((Polynomial.mapRingHom (C : R →+* R[X])).comp β)

/-- Coassociativity at one particular ring element. -/
def CoassociativeAt (β : R →+* R[X]) (r : R) : Prop :=
  (β r).map β = taylor (X : R[X]) ((β r).map (C : R →+* R[X]))

@[simp]
theorem iterateHom_apply (β : R →+* R[X]) (r : R) :
    iterateHom β r = (β r).map β := rfl

@[simp]
theorem addParameterHom_apply (β : R →+* R[X]) (r : R) :
    addParameterHom β r = taylor (X : R[X]) ((β r).map (C : R →+* R[X])) := rfl

/-- The two-parameter substitutions agree at outer parameter zero. -/
theorem outer_constantCoeff_agrees (β : R →+* R[X])
    (hβ : ∀ r, (β r).coeff 0 = r) (r : R) :
    Polynomial.constantCoeff (iterateHom β r) =
      Polynomial.constantCoeff (addParameterHom β r) := by
  change ((β r).map β).coeff 0 =
    (taylor (X : R[X]) ((β r).map (C : R →+* R[X]))).coeff 0
  rw [Polynomial.coeff_map, hβ, CoactionLND.coeff_universal_translate]
  simp

/-- Group law on the base coordinates gives equality of the two iterated
frames by normalized polynomial-frame uniqueness. -/
theorem coassociative_frame [IsReduced R]
    (β : R →+* R[X]) (hβ : ∀ r, (β r).coeff 0 = r)
    (F : Frame R)
    (hbase : CoassociativeAt β (F.a*F.b) ∧
      CoassociativeAt β (F.d*F.c) ∧ CoassociativeAt β (F.d*F.b)) :
    F.map (iterateHom β) = F.map (addParameterHom β) := by
  let : IsReduced R[X] := ⟨by
    intro p hp
    ext n
    simpa using isNilpotent_iff_eq_zero.mp ((Polynomial.isNilpotent_iff.mp hp) n)⟩
  apply normalized_univariate_unique
  · change iterateHom β F.a * iterateHom β F.b =
      addParameterHom β F.a * addParameterHom β F.b ∧
      iterateHom β F.d * iterateHom β F.c =
      addParameterHom β F.d * addParameterHom β F.c ∧
      iterateHom β F.d * iterateHom β F.b =
      addParameterHom β F.d * addParameterHom β F.b
    simpa only [iterateHom_apply, addParameterHom_apply, CoassociativeAt,
      map_mul, Polynomial.map_mul, Polynomial.taylor_mul] using hbase
  · apply Frame.ext <;> exact outer_constantCoeff_agrees β hβ _

/-- Coassociativity therefore holds on each of the four frame entries. -/
theorem coassociative_on_frame_entries [IsReduced R]
    (β : R →+* R[X]) (hβ : ∀ r, (β r).coeff 0 = r)
    (F : Frame R)
    (hbase : CoassociativeAt β (F.a*F.b) ∧
      CoassociativeAt β (F.d*F.c) ∧ CoassociativeAt β (F.d*F.b)) :
    CoassociativeAt β F.a ∧ CoassociativeAt β F.d ∧
      CoassociativeAt β F.b ∧ CoassociativeAt β F.c := by
  have h := coassociative_frame β hβ F hbase
  exact ⟨congrArg Frame.a h, congrArg Frame.d h, congrArg Frame.b h, congrArg Frame.c h⟩

end FrameLift
end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# The action law for a normalized lift to the determinant algebra

The polynomial family constructed from a normalized determinant frame is not
assumed to be an action.  This file proves its additive group law from that of
the base family, using the uniqueness of normalized frames.
-/

noncomputable section
namespace StableCoordinate.FrameLiftCoassoc

open Polynomial
open CoactionLND

variable {k B A : Type*} [CommRing k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra k A]

/-- Applying the lifted family twice, with two independent parameters. -/
def iterateMap (β : A →ₐ[k] A[X]) : A →ₐ[k] A[X][X] :=
  (Polynomial.mapAlgHom β).comp β

/-- Applying the lifted family at the sum of two independent parameters. -/
def sumParameterMap (β : A →ₐ[k] A[X]) : A →ₐ[k] A[X][X] :=
  ((Polynomial.taylorAlgHom (X : A[X])).restrictScalars k).comp
    ((Polynomial.mapAlgHom (Polynomial.CAlgHom : A →ₐ[k] A[X])).comp β)

@[simp] theorem iterateMap_apply (β : A →ₐ[k] A[X]) (r : A) :
    iterateMap β r = (β r).map β.toRingHom := rfl

@[simp] theorem sumParameterMap_apply (β : A →ₐ[k] A[X]) (r : A) :
    sumParameterMap β r =
      taylor (X : A[X]) ((β r).map (C : A →+* A[X])) := rfl

/-- Equality of the two action-law maps can be tested on the five actual
quotient generators, and not merely on their values at complex points. -/
theorem coassoc_of_generators
    (β : Obstruction.C k →ₐ[k] (Obstruction.C k)[X])
    (h : ∀ i : Fin 5,
      (β (Obstruction.cX k i)).map β.toRingHom =
        taylor (X : (Obstruction.C k)[X])
          ((β (Obstruction.cX k i)).map (C : Obstruction.C k →+* (Obstruction.C k)[X]))) :
    ∀ r, (β r).map β.toRingHom =
      taylor (X : (Obstruction.C k)[X]) ((β r).map (C : Obstruction.C k →+* (Obstruction.C k)[X])) := by
  have heq : iterateMap β = sumParameterMap β := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change iterateMap β (Obstruction.cX k i) = sumParameterMap β (Obstruction.cX k i)
    exact h i
  intro r
  exact AlgHom.congr_fun heq r

/-- A normalized family on the actual determinant quotient extending a base
additive action automatically satisfies the complete bivariate action law. -/
theorem coassoc_of_normalized_extension
    [IsReduced (Obstruction.C k)]
    (α : PolynomialAdditiveAction k (Obstruction.B k))
    (β : Obstruction.C k →ₐ[k] (Obstruction.C k)[X])
    (hidentity : ∀ r, (β r).coeff 0 = r)
    (hbase : ∀ b, β (BundleCharts.baseMap k b) =
      (α.toAlgHom b).map (BundleCharts.baseMap k).toRingHom) :
    ∀ r, (β r).map β.toRingHom =
      taylor (X : (Obstruction.C k)[X])
        ((β r).map (C : Obstruction.C k →+* (Obstruction.C k)[X])) := by
  let F : FrameLift.Frame (Obstruction.C k) :=
    ⟨Obstruction.cX k 0, Obstruction.cX k 1,
      Obstruction.cX k 2, Obstruction.cX k 3,
      sub_eq_zero.mp (Obstruction.c_relation k)⟩
  have hcoord (i : Fin 4) : FrameLift.CoassociativeAt β.toRingHom
      (BundleCharts.baseMap k (Obstruction.bX k i)) :=
    coassoc_on_image_of_extension α β (BundleCharts.baseMap k) hbase (Obstruction.bX k i)
  have hx : BundleCharts.baseMap k (Obstruction.bX k 0) =
      Obstruction.cX k 0 * Obstruction.cX k 2 := by
    change BundleCharts.baseMap k (BundleCharts.qgen k 0) = BundleCharts.dgen k 0 * BundleCharts.dgen k 2
    exact BundleCharts.baseMap_qgen k 0
  have hy : BundleCharts.baseMap k (Obstruction.bX k 1) =
      Obstruction.cX k 1 * Obstruction.cX k 3 := by
    change BundleCharts.baseMap k (BundleCharts.qgen k 1) = BundleCharts.dgen k 1 * BundleCharts.dgen k 3
    exact BundleCharts.baseMap_qgen k 1
  have hz : BundleCharts.baseMap k (Obstruction.bX k 2) =
      Obstruction.cX k 1 * Obstruction.cX k 2 := by
    change BundleCharts.baseMap k (BundleCharts.qgen k 2) = BundleCharts.dgen k 1 * BundleCharts.dgen k 2
    exact BundleCharts.baseMap_qgen k 2
  have hu : BundleCharts.baseMap k (Obstruction.bX k 3) =
      Obstruction.cX k 4 := by
    change BundleCharts.baseMap k (BundleCharts.qgen k 3) = BundleCharts.dgen k 4
    exact BundleCharts.baseMap_qgen k 3
  have hab : FrameLift.CoassociativeAt β.toRingHom (F.a * F.b) := by
    simpa only [hx] using hcoord 0
  have hdc : FrameLift.CoassociativeAt β.toRingHom (F.d * F.c) := by
    simpa only [hy] using hcoord 1
  have hdb : FrameLift.CoassociativeAt β.toRingHom (F.d * F.b) := by
    simpa only [hz] using hcoord 2
  have hF := FrameLift.coassociative_on_frame_entries β.toRingHom hidentity F
    ⟨hab, hdc, hdb⟩
  apply coassoc_of_generators β
  intro i
  fin_cases i
  · exact hF.1
  · exact hF.2.1
  · exact hF.2.2.1
  · exact hF.2.2.2
  · change FrameLift.CoassociativeAt β.toRingHom (Obstruction.cX k 4)
    simpa only [hu] using hcoord 3

/-- Construct the genuine additive action from a normalized extending family.
The family is supplied by the separately proved determinant-frame construction;
its group law is proved here, not taken as an assumption. -/
def actionOfNormalizedExtension
    [IsReduced (Obstruction.C k)]
    (α : PolynomialAdditiveAction k (Obstruction.B k))
    (β : Obstruction.C k →ₐ[k] (Obstruction.C k)[X])
    (hidentity : ∀ r, (β r).coeff 0 = r)
    (hbase : ∀ b, β (BundleCharts.baseMap k b) =
      (α.toAlgHom b).map (BundleCharts.baseMap k).toRingHom) :
    PolynomialAdditiveAction k (Obstruction.C k) where
  toAlgHom := β
  identity := hidentity
  coassoc := coassoc_of_normalized_extension α β hidentity hbase

@[simp] theorem actionOfNormalizedExtension_toAlgHom
    [IsReduced (Obstruction.C k)]
    (α : PolynomialAdditiveAction k (Obstruction.B k))
    (β : Obstruction.C k →ₐ[k] (Obstruction.C k)[X])
    (hidentity : ∀ r, (β r).coeff 0 = r)
    (hbase : ∀ b, β (BundleCharts.baseMap k b) =
      (α.toAlgHom b).map (BundleCharts.baseMap k).toRingHom) :
    (actionOfNormalizedExtension α β hidentity hbase).toAlgHom = β := rfl

end StableCoordinate.FrameLiftCoassoc

end

end OAI
end
end

section
section
namespace OAI

/-!
# Negative weights cannot occur in a nonnegatively generated subalgebra

We use Laurent polynomial coactions to express an integral weight.  The
argument applies directly inside an ambient algebra: no reflection of a
quotient grading and no injectivity of a chosen polynomial presentation is
required.  In the determinant algebra, the subalgebra generated by `a,d,u`
has only nonnegative fiber weights, whereas the last coefficient in the
source rigidity argument would have weight `-2`.
-/

namespace StableCoordinate
namespace LaurentWeightObstruction

open LaurentPolynomial
open scoped LaurentPolynomial

noncomputable section

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Laurent polynomials with no negative powers, viewed as a `k`-subalgebra. -/
def nonnegativePart : Subalgebra k A[T;T⁻¹] :=
  (Polynomial.toLaurentAlg (R := A)).range.restrictScalars k

/-- A single nonnegative Laurent monomial is an ordinary polynomial. -/
theorem single_mem_nonnegativePart (n : ℤ) (hn : 0 ≤ n) (a : A) :
    AddMonoidAlgebra.single n a ∈ nonnegativePart (k := k) (A := A) := by
  lift n to ℕ using hn
  change ∃ p : Polynomial A, p.toLaurent = AddMonoidAlgebra.single (n : ℤ) a
  exact ⟨Polynomial.monomial n a, by
    simp [LaurentPolynomial.single_eq_C_mul_T, Polynomial.toLaurent_C_mul_T]⟩

/-- An ordinary polynomial cannot equal a nonzero Laurent monomial of
strictly negative degree. -/
theorem eq_zero_of_single_mem_nonnegativePart {n : ℤ} (hn : n < 0) {a : A}
    (h : AddMonoidAlgebra.single n a ∈ nonnegativePart (k := k) (A := A)) :
    a = 0 := by
  obtain ⟨p, hp⟩ := h
  change p.toLaurent = AddMonoidAlgebra.single n a at hp
  have hp0 : p = 0 := by
    calc
      p = LaurentPolynomial.trunc p.toLaurent := (Polynomial.trunc_toLaurent p).symm
      _ = LaurentPolynomial.trunc (AddMonoidAlgebra.single n a) := congrArg _ hp
      _ = 0 := by
        rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.trunc_C_mul_T]
        simp [not_le.mpr hn]
  have hs : AddMonoidAlgebra.single n a = (0 : A[T;T⁻¹]) := by
    rw [← hp, hp0, map_zero]
  have hc := congrArg (fun f : A[T;T⁻¹] => f.coeff n) hs
  simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hc

/-- If every element of a generating set has nonnegative weights under an
algebra homomorphism to Laurent polynomials, then its generated subalgebra
does too. -/
theorem adjoin_mem_nonnegativePart
    (ρ : A →ₐ[k] A[T;T⁻¹]) {s : Set A}
    (hs : ∀ a ∈ s, ρ a ∈ nonnegativePart (k := k) (A := A))
    {a : A} (ha : a ∈ Algebra.adjoin k s) :
    ρ a ∈ nonnegativePart (k := k) (A := A) := by
  have hle : Algebra.adjoin k s ≤ (nonnegativePart (k := k) (A := A)).comap ρ :=
    Algebra.adjoin_le hs
  exact hle ha

/-- Evaluation with each variable tagged by its integral weight. -/
def weightedEval {σ : Type*} (w : σ → ℤ) (f : σ → A) :
    MvPolynomial σ k →ₐ[k] A[T;T⁻¹] :=
  MvPolynomial.aeval fun i => AddMonoidAlgebra.single (w i) (f i)

/-- A homogeneous polynomial evaluates to one Laurent monomial under the
weighted evaluation homomorphism. -/
theorem weightedEval_of_homogeneous {σ : Type*} (w : σ → ℤ) (f : σ → A)
    {p : MvPolynomial σ k} {n : ℤ} (hp : p.IsWeightedHomogeneous w n) :
    weightedEval w f p = AddMonoidAlgebra.single n (MvPolynomial.aeval f p) := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [weightedEval]
  | add p q hp hq ihp ihq =>
      simp only [map_add, ihp, ihq, AddMonoidAlgebra.single_add]
  | monomial d r hw =>
      simp only [weightedEval, MvPolynomial.aeval_monomial,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.finsuppProd_single,
        LaurentPolynomial.algebraMap_apply, ← LaurentPolynomial.single_eq_C,
        AddMonoidAlgebra.single_mul_single, zero_add]
      rw [← Finsupp.weight_apply, hw]

/-- Coefficient extraction from weighted evaluation is evaluation of the
corresponding weighted homogeneous component. -/
theorem coeff_weightedEval {σ : Type*} (w : σ → ℤ) (f : σ → A)
    (p : MvPolynomial σ k) (n : ℤ) :
    (weightedEval w f p).coeff n =
      MvPolynomial.aeval f (MvPolynomial.weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial d r =>
      have hd : (MvPolynomial.monomial d r).IsWeightedHomogeneous w (Finsupp.weight w d) :=
        MvPolynomial.isWeightedHomogeneous_monomial w d r rfl
      rw [weightedEval_of_homogeneous w f hd]
      by_cases h : Finsupp.weight w d = n
      · subst n
        rw [MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same hd]
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · rw [MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne n hd (Ne.symm h)]
        simp only [map_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right h]

end
end LaurentWeightObstruction
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# An integral weight coaction on a homogeneous principal quotient

This construction supplies the fiber-weight action for the actual
presentation `k[a,d,b,c,u]/(ac-bd-1)`.  It works for an arbitrary
weighted-homogeneous principal relation and uses genuine quotient algebra
homomorphisms.  Its hypotheses are construction data, not assumptions added
to the principal package.
-/

namespace StableCoordinate
namespace HomogeneousQuotientWeight

open MvPolynomial
open scoped LaurentPolynomial

noncomputable section

variable {k σ : Type*} [CommRing k]

/-- The principal quotient determined by a relation. -/
abbrev QuotientRing (H : MvPolynomial σ k) :=
  MvPolynomial σ k ⧸ Ideal.span ({H} : Set (MvPolynomial σ k))

/-- The coordinate images in a principal quotient. -/
def generator (H : MvPolynomial σ k) (i : σ) : QuotientRing H :=
  Ideal.Quotient.mk _ (X i)

@[simp]
theorem aeval_variable (H : MvPolynomial σ k) (p : MvPolynomial σ k) :
    aeval (generator H) p = (Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p := by
  have h : aeval (generator H) = (Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) := by
    ext i
    simp [generator]
  exact congrArg (fun f => f p) h

@[simp]
theorem defining_relation_zero (H : MvPolynomial σ k) :
    (Ideal.Quotient.mkₐ k _ : MvPolynomial σ k →ₐ[k] QuotientRing H) H = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton H)

/-- Weighted evaluation annihilates a weighted-homogeneous defining relation. -/
theorem weightedEval_relation_zero (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) :
    LaurentWeightObstruction.weightedEval w (generator H) H = 0 := by
  rw [LaurentWeightObstruction.weightedEval_of_homogeneous w (generator H) hH]
  simp

/-- The Laurent weight coaction on the principal quotient by a homogeneous relation. -/
def coaction (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) :
    QuotientRing H →ₐ[k] LaurentPolynomial (QuotientRing H) :=
  Ideal.Quotient.liftₐ _ (LaurentWeightObstruction.weightedEval w (generator H))
    (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, weightedEval_relation_zero w H hH, zero_mul])

@[simp]
theorem coaction_mk (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (p : MvPolynomial σ k) :
    coaction w H hH ((Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p) =
      LaurentWeightObstruction.weightedEval w (generator H) p := rfl

@[simp]
theorem coaction_variable (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (i : σ) :
    coaction w H hH (generator H i) =
      AddMonoidAlgebra.single (w i) (generator H i) := by
  change LaurentWeightObstruction.weightedEval w (generator H) (X i) = _
  simp [LaurentWeightObstruction.weightedEval]

/-- A homogeneous polynomial representative gives the expected weight
identity in the quotient algebra. -/
theorem coaction_mk_of_homogeneous (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) {p : MvPolynomial σ k} {m : ℤ}
    (hp : p.IsWeightedHomogeneous w m) :
    coaction w H hH ((Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p) =
      AddMonoidAlgebra.single m ((Ideal.Quotient.mkₐ k _ :
        MvPolynomial σ k →ₐ[k] QuotientRing H) p) := by
  rw [coaction_mk, LaurentWeightObstruction.weightedEval_of_homogeneous w (generator H) hp]
  simp

/-- Coefficients of the quotient coaction are the images of polynomial
weighted components.  In particular, component projection is independent
of the chosen representative. -/
theorem coeff_coaction_mk (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (p : MvPolynomial σ k) (m : ℤ) :
    (coaction w H hH ((Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p)).coeff m =
      (Ideal.Quotient.mkₐ k _ : MvPolynomial σ k →ₐ[k] QuotientRing H)
        (weightedHomogeneousComponent w m p) := by
  rw [coaction_mk, LaurentWeightObstruction.coeff_weightedEval, aeval_variable]

/-- A well-defined linear projection to an integral weight in the quotient. -/
def component (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (m : ℤ) :
    QuotientRing H →ₗ[k] QuotientRing H :=
  (Finsupp.lapply m).comp
    ((AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap.comp (coaction w H hH).toLinearMap)

@[simp]
theorem component_apply (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (m : ℤ) (q : QuotientRing H) :
    component w H hH m q = (coaction w H hH q).coeff m := rfl

@[simp]
theorem component_mk (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (p : MvPolynomial σ k) (m : ℤ) :
    component w H hH m ((Ideal.Quotient.mkₐ k _ :
      MvPolynomial σ k →ₐ[k] QuotientRing H) p) =
      (Ideal.Quotient.mkₐ k _ : MvPolynomial σ k →ₐ[k] QuotientRing H)
        (weightedHomogeneousComponent w m p) := coeff_coaction_mk w H hH p m

/-- The image definition of a weight piece in a homogeneous principal quotient. -/
def piece (w : σ → ℤ) (H : MvPolynomial σ k) (m : ℤ) :
    Submodule k (QuotientRing H) :=
  (weightedHomogeneousSubmodule k w m).map
    (Ideal.Quotient.mkₐ k (Ideal.span ({H} : Set (MvPolynomial σ k)))).toLinearMap

/-- A projected component belongs to the corresponding image piece. -/
theorem component_mem_piece (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (m : ℤ) (q : QuotientRing H) :
    component w H hH m q ∈ piece w H m := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {H}) q
  rw [component_mk]
  exact ⟨weightedHomogeneousComponent w m p,
    weightedHomogeneousComponent_isWeightedHomogeneous m p, rfl⟩

/-- Elements of an image piece have the corresponding single-monomial
coaction, and conversely the coaction identity detects the image piece. -/
theorem mem_piece_iff_coaction (w : σ → ℤ) (H : MvPolynomial σ k) {n : ℤ}
    (hH : H.IsWeightedHomogeneous w n) (m : ℤ) (q : QuotientRing H) :
    q ∈ piece w H m ↔ coaction w H hH q = AddMonoidAlgebra.single m q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact coaction_mk_of_homogeneous w H hH hp
  · intro hq
    have heq : component w H hH m q = q := by
      rw [component_apply, hq]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [← heq]
    exact component_mem_piece w H hH m q

end
end HomogeneousQuotientWeight
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Fiber weights on the actual determinant quotient

The Laurent coaction is induced by the exact weights `(1,1,-1,-1,0)` on
`a,d,b,c,u`.  We establish the final weight contradiction in the actual
quotient ring, not just in an abstract polynomial algebra: an element in
the image of `k[a,d,u]` with negative fiber weight is zero.
-/

namespace StableCoordinate
namespace DeterminantWeights

open MvPolynomial
open DeterminantRing
open scoped LaurentPolynomial

noncomputable section

variable (k : Type*) [CommRing k]

/-- The determinant relation is homogeneous of fiber weight zero. -/
theorem relation_fiber_homogeneous :
    (relation k).IsWeightedHomogeneous Obstruction.fiberWeight 0 := by
  have hac : (X 0 * X 3 : P k).IsWeightedHomogeneous Obstruction.fiberWeight 0 := by
    simpa [Obstruction.fiberWeight] using
      (isWeightedHomogeneous_X k Obstruction.fiberWeight (0 : Fin 5)).mul
        (isWeightedHomogeneous_X k Obstruction.fiberWeight (3 : Fin 5))
  have hbd : (X 2 * X 1 : P k).IsWeightedHomogeneous Obstruction.fiberWeight 0 := by
    simpa [Obstruction.fiberWeight] using
      (isWeightedHomogeneous_X k Obstruction.fiberWeight (2 : Fin 5)).mul
        (isWeightedHomogeneous_X k Obstruction.fiberWeight (1 : Fin 5))
  exact (weightedHomogeneousSubmodule k Obstruction.fiberWeight 0).sub_mem
    ((weightedHomogeneousSubmodule k Obstruction.fiberWeight 0).sub_mem hac hbd)
    (isWeightedHomogeneous_one k Obstruction.fiberWeight)

/-- The genuine fiber-weight coaction on `k[a,d,b,c,u]/(ac-bd-1)`. -/
def fiberCoaction : C k →ₐ[k] LaurentPolynomial (C k) :=
  HomogeneousQuotientWeight.coaction Obstruction.fiberWeight (relation k)
    (relation_fiber_homogeneous k)

@[simp]
theorem fiberCoaction_generator (i : Fin 5) :
    fiberCoaction k (generator k i) =
      AddMonoidAlgebra.single (Obstruction.fiberWeight i) (generator k i) :=
  HomogeneousQuotientWeight.coaction_variable _ _ _ i

@[simp] theorem fiberCoaction_a :
    fiberCoaction k (a k) = AddMonoidAlgebra.single 1 (a k) := by
  simp [a, Obstruction.fiberWeight]
@[simp] theorem fiberCoaction_d :
    fiberCoaction k (d k) = AddMonoidAlgebra.single 1 (d k) := by
  simp [d, Obstruction.fiberWeight]
@[simp] theorem fiberCoaction_b :
    fiberCoaction k (b k) = AddMonoidAlgebra.single (-1) (b k) := by
  simp [b, Obstruction.fiberWeight]
@[simp] theorem fiberCoaction_c :
    fiberCoaction k (c k) = AddMonoidAlgebra.single (-1) (c k) := by
  simp [c, Obstruction.fiberWeight]
@[simp] theorem fiberCoaction_u :
    fiberCoaction k (u k) = AddMonoidAlgebra.single 0 (u k) := by
  simp [u, Obstruction.fiberWeight]

/-- The first quadric coordinate `x=ab` is fixed by fiber scaling. -/
@[simp] theorem fiberCoaction_ab :
    fiberCoaction k (a k * b k) = AddMonoidAlgebra.single 0 (a k * b k) := by
  rw [map_mul, fiberCoaction_a, fiberCoaction_b, AddMonoidAlgebra.single_mul_single]
  norm_num

/-- The second quadric coordinate `y=dc` is fixed by fiber scaling. -/
@[simp] theorem fiberCoaction_dc :
    fiberCoaction k (d k * c k) = AddMonoidAlgebra.single 0 (d k * c k) := by
  rw [map_mul, fiberCoaction_d, fiberCoaction_c, AddMonoidAlgebra.single_mul_single]
  norm_num

/-- The third quadric coordinate `z=db` is fixed by fiber scaling. -/
@[simp] theorem fiberCoaction_db :
    fiberCoaction k (d k * b k) = AddMonoidAlgebra.single 0 (d k * b k) := by
  rw [map_mul, fiberCoaction_d, fiberCoaction_b, AddMonoidAlgebra.single_mul_single]
  norm_num

/-- Homogeneous images in the quotient satisfy the corresponding Laurent
weight identity. -/
theorem fiberCoaction_mk_of_homogeneous {p : P k} {n : ℤ}
    (hp : p.IsWeightedHomogeneous Obstruction.fiberWeight n) :
    fiberCoaction k (mk k p) = AddMonoidAlgebra.single n (mk k p) :=
  HomogeneousQuotientWeight.coaction_mk_of_homogeneous _ _ _ hp

/-- Membership in the polynomial subalgebra generated by `a,d,u` gives only
nonnegative fiber powers. -/
theorem fiberCoaction_mem_nonnegative_of_mem_baseRange {q : C k}
    (hq : q ∈ (baseMap (k := k)).range) :
    fiberCoaction k q ∈ LaurentWeightObstruction.nonnegativePart
      (k := k) (A := C k) := by
  have hq' : q ∈ Algebra.adjoin k (Set.range ![a k, d k, u k]) := by
    simpa only [baseMap, MvPolynomial.aeval_range] using hq
  apply LaurentWeightObstruction.adjoin_mem_nonnegativePart (fiberCoaction k) _ hq'
  rintro x ⟨i, rfl⟩
  fin_cases i
  · simpa [Obstruction.fiberWeight, a, d, u] using LaurentWeightObstruction.single_mem_nonnegativePart
      (k := k) (1 : ℤ) (by norm_num) (a k)
  · simpa [Obstruction.fiberWeight, a, d, u] using LaurentWeightObstruction.single_mem_nonnegativePart
      (k := k) (1 : ℤ) (by norm_num) (d k)
  · simpa [Obstruction.fiberWeight, a, d, u] using LaurentWeightObstruction.single_mem_nonnegativePart
      (k := k) (0 : ℤ) (by norm_num) (u k)

/-- The final rigidity obstruction in the actual determinant quotient,
stated directly using its fiber coaction. -/
theorem eq_zero_of_mem_baseRange_of_negative_weight {q : C k}
    (hq : q ∈ (baseMap (k := k)).range) {n : ℤ} (hn : n < 0)
    (hweight : fiberCoaction k q = AddMonoidAlgebra.single n q) : q = 0 := by
  apply LaurentWeightObstruction.eq_zero_of_single_mem_nonnegativePart (k := k) hn
  rw [← hweight]
  exact fiberCoaction_mem_nonnegative_of_mem_baseRange k hq

/-- The same obstruction for the image definition of a homogeneous quotient
piece.  This is the interface consumed by a quotient grading. -/
theorem eq_zero_of_mem_baseRange_of_homogeneous_representative {q : C k}
    (hq : q ∈ (baseMap (k := k)).range) {n : ℤ} (hn : n < 0)
    (hh : ∃ p : P k, p.IsWeightedHomogeneous Obstruction.fiberWeight n ∧ mk k p = q) :
    q = 0 := by
  obtain ⟨p, hp, rfl⟩ := hh
  exact eq_zero_of_mem_baseRange_of_negative_weight k hq hn
    (fiberCoaction_mk_of_homogeneous k hp)

/-- Image-submodule form of the final obstruction; this matches the
standard grading on a quotient by a homogeneous relation. -/
theorem eq_zero_of_mem_baseRange_of_mem_homogeneous_piece {q : C k}
    (hq : q ∈ (baseMap (k := k)).range) {n : ℤ} (hn : n < 0)
    (hh : q ∈ (weightedHomogeneousSubmodule k Obstruction.fiberWeight n).map
      (mk k).toLinearMap) : q = 0 := by
  obtain ⟨p, hp, hpq⟩ := hh
  exact eq_zero_of_mem_baseRange_of_homogeneous_representative k hq hn ⟨p, hp, hpq⟩

end
end DeterminantWeights
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Fiber-weight compatibility of normalized lifts on the determinant quotient

This specializes normalized-frame uniqueness to the actual source rings and the
actual Laurent fiber coaction.  A normalized polynomial lift extending a base
polynomial family has the exact fiber weights coefficient by coefficient; no
fiber-linearity or equivariance is assumed of the chosen lift.
-/

noncomputable section
namespace StableCoordinate.DeterminantLiftWeights

open Polynomial FrameLift DeterminantRing DeterminantWeights

variable (k : Type*) [Field k]

-- Fix the polynomial coefficient structure to the commutative-ring projection.
-- It is definitionally the usual Laurent semiring, but this guides inference
-- through Polynomial's semiring-indexed type.
local instance laurentSemiring : Semiring (LaurentPolynomial (C k)) :=
  (inferInstance : CommRing (LaurentPolynomial (C k))).toSemiring

local instance determinantDomain : IsDomain (C k) :=
  DeterminantDomain.determinantRing_isDomain k

/-- The original determinant frame on `SL₂ × A¹`. -/
def sourceFrame : Frame (C k) where
  a := a k
  d := d k
  b := b k
  c := c k
  determinant := determinant_relation k

/-- The invertible Laurent parameter of fiber scaling. -/
def parameterUnit : (LaurentPolynomial (C k))ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

/-- Constant Laurent polynomials as a base-algebra map. -/
def constants : C k →ₐ[k] LaurentPolynomial (C k) where
  toRingHom := LaurentPolynomial.C
  commutes' := by intro r; rfl

@[simp] theorem constants_apply (r : C k) : constants k r = LaurentPolynomial.C r := rfl

/-- The actual base-quadric inclusion; definitions agree with the chart API. -/
abbrev quadricMap : BundleCharts.QuadricRing k →ₐ[k] C k := BundleCharts.baseMap k

/-- The original source frame has the prescribed scaling, with no assumption. -/
theorem sourceFrame_scales :
    (sourceFrame k).map (fiberCoaction k).toRingHom =
      Frame.scale (R := LaurentPolynomial (C k))
        ((sourceFrame k).map (constants k).toRingHom) (parameterUnit k) := by
  apply Frame.ext
  · change fiberCoaction k (a k) = LaurentPolynomial.T 1 * LaurentPolynomial.C (a k)
    rw [fiberCoaction_a, LaurentPolynomial.single_eq_C_mul_T]
    exact mul_comm (LaurentPolynomial.C (a k)) (LaurentPolynomial.T 1)
  · change fiberCoaction k (d k) = LaurentPolynomial.T 1 * LaurentPolynomial.C (d k)
    rw [fiberCoaction_d, LaurentPolynomial.single_eq_C_mul_T]
    exact mul_comm (LaurentPolynomial.C (d k)) (LaurentPolynomial.T 1)
  · change fiberCoaction k (b k) = LaurentPolynomial.T (-1) * LaurentPolynomial.C (b k)
    rw [fiberCoaction_b, LaurentPolynomial.single_eq_C_mul_T]
    exact mul_comm (LaurentPolynomial.C (b k)) (LaurentPolynomial.T (-1))
  · change fiberCoaction k (c k) = LaurentPolynomial.T (-1) * LaurentPolynomial.C (c k)
    rw [fiberCoaction_c, LaurentPolynomial.single_eq_C_mul_T]
    exact mul_comm (LaurentPolynomial.C (c k)) (LaurentPolynomial.T (-1))

/-- The base-quadric subalgebra is fixed by the fiber coaction. -/
theorem fiberCoaction_quadricMap :
    (fiberCoaction k).comp (quadricMap k) = (constants k).comp (quadricMap k) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change fiberCoaction k (BundleCharts.baseMap k (BundleCharts.qgen k i)) =
    constants k (BundleCharts.baseMap k (BundleCharts.qgen k i))
  rw [BundleCharts.baseMap_qgen]
  fin_cases i
  · change fiberCoaction k (a k * b k) = LaurentPolynomial.C (a k * b k)
    rw [map_mul, fiberCoaction_a, fiberCoaction_b, AddMonoidAlgebra.single_mul_single]
    norm_num [LaurentPolynomial.single_eq_C]
  · change fiberCoaction k (d k * c k) = LaurentPolynomial.C (d k * c k)
    rw [map_mul, fiberCoaction_d, fiberCoaction_c, AddMonoidAlgebra.single_mul_single]
    norm_num [LaurentPolynomial.single_eq_C]
  · change fiberCoaction k (d k * b k) = LaurentPolynomial.C (d k * b k)
    rw [map_mul, fiberCoaction_d, fiberCoaction_b, AddMonoidAlgebra.single_mul_single]
    norm_num [LaurentPolynomial.single_eq_C]
  · change fiberCoaction k (u k) = LaurentPolynomial.C (u k)
    rw [fiberCoaction_u, LaurentPolynomial.single_eq_C]

/-- A normalized polynomial frame above three base polynomial functions is
fiber-equivariant in the source's actual determinant ring. -/
theorem normalized_lift_scaling
    (F : Frame (C k)[X]) (x y z : (BundleCharts.QuadricRing k)[X])
    (hx : F.a * F.b = x.map (quadricMap k).toRingHom)
    (hy : F.d * F.c = y.map (quadricMap k).toRingHom)
    (hz : F.d * F.b = z.map (quadricMap k).toRingHom)
    (hnormal : F.map Polynomial.constantCoeff = sourceFrame k) :
    F.map (Polynomial.mapRingHom (fiberCoaction k).toRingHom) =
      Frame.scale (R := (LaurentPolynomial (C k))[X])
        (F.map (Polynomial.mapRingHom (constants k).toRingHom))
        (Units.map (Polynomial.C : LaurentPolynomial (C k) →+*
          (LaurentPolynomial (C k))[X]).toMonoidHom (parameterUnit k)) := by
  apply normalized_frame_scaling_of_base (R := C k) (S := LaurentPolynomial (C k)) F (sourceFrame k)
    (quadricMap k).toRingHom (fiberCoaction k).toRingHom
    (constants k).toRingHom (parameterUnit k) ?_ x y z hx hy hz hnormal
    (sourceFrame_scales k)
  exact congrArg AlgHom.toRingHom (fiberCoaction_quadricMap k)

/-- Every coefficient of the positive/negative frame coordinates has its
prescribed fiber weight.  In particular the infinitesimal coefficients have
weights `1,1,-1,-1`; no weight hypothesis has been placed on the lift itself. -/
theorem normalized_lift_coefficient_weights
    (F : Frame (C k)[X]) (x y z : (BundleCharts.QuadricRing k)[X])
    (hx : F.a * F.b = x.map (quadricMap k).toRingHom)
    (hy : F.d * F.c = y.map (quadricMap k).toRingHom)
    (hz : F.d * F.b = z.map (quadricMap k).toRingHom)
    (hnormal : F.map Polynomial.constantCoeff = sourceFrame k) (n : ℕ) :
    fiberCoaction k (F.a.coeff n) = AddMonoidAlgebra.single 1 (F.a.coeff n) ∧
    fiberCoaction k (F.d.coeff n) = AddMonoidAlgebra.single 1 (F.d.coeff n) ∧
    fiberCoaction k (F.b.coeff n) = AddMonoidAlgebra.single (-1) (F.b.coeff n) ∧
    fiberCoaction k (F.c.coeff n) = AddMonoidAlgebra.single (-1) (F.c.coeff n) := by
  have h := coefficient_scaling (R := C k) (S := LaurentPolynomial (C k)) F (fiberCoaction k).toRingHom
    (constants k).toRingHom (parameterUnit k)
    (normalized_lift_scaling k F x y z hx hy hz hnormal) n
  change fiberCoaction k (F.a.coeff n) = LaurentPolynomial.T 1 * LaurentPolynomial.C (F.a.coeff n) ∧
    fiberCoaction k (F.d.coeff n) = LaurentPolynomial.T 1 * LaurentPolynomial.C (F.d.coeff n) ∧
    fiberCoaction k (F.b.coeff n) = LaurentPolynomial.T (-1) * LaurentPolynomial.C (F.b.coeff n) ∧
    fiberCoaction k (F.c.coeff n) = LaurentPolynomial.T (-1) * LaurentPolynomial.C (F.c.coeff n) at h
  simp only [LaurentPolynomial.single_eq_C_mul_T]
  exact ⟨h.1.trans (mul_comm (LaurentPolynomial.T 1) (LaurentPolynomial.C (F.a.coeff n))),
    h.2.1.trans (mul_comm (LaurentPolynomial.T 1) (LaurentPolynomial.C (F.d.coeff n))),
    h.2.2.1.trans (mul_comm (LaurentPolynomial.T (-1)) (LaurentPolynomial.C (F.b.coeff n))),
    h.2.2.2.trans (mul_comm (LaurentPolynomial.T (-1)) (LaurentPolynomial.C (F.c.coeff n)))⟩

/-- Every polynomial coefficient pulled back from the base quadric is fixed by
fiber scaling. -/
theorem base_polynomial_coefficient_fixed (p : (BundleCharts.QuadricRing k)[X]) (n : ℕ) :
    fiberCoaction k ((p.map (quadricMap k).toRingHom).coeff n) =
      AddMonoidAlgebra.single 0 ((p.map (quadricMap k).toRingHom).coeff n) := by
  rw [Polynomial.coeff_map]
  have h := DFunLike.congr_fun (fiberCoaction_quadricMap k) (p.coeff n)
  change fiberCoaction k (quadricMap k (p.coeff n)) =
    LaurentPolynomial.C (quadricMap k (p.coeff n)) at h
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    LaurentPolynomial.single_eq_C] using h

/-- An arbitrary normalized polynomial lift of a base polynomial family has
exactly the five source fiber weights, coefficient by coefficient.  In
particular no linearity, group law, or equivariance is assumed of the lift. -/
theorem generator_coefficient_weights_of_normalized_lift
    (φ : C k →ₐ[k] (C k)[X])
    (β : BundleCharts.QuadricRing k →ₐ[k] (BundleCharts.QuadricRing k)[X])
    (hext : ∀ p, φ (quadricMap k p) = (β p).map (quadricMap k).toRingHom)
    (hidentity : ∀ q, (φ q).coeff 0 = q) (i : Fin 5) (n : ℕ) :
    fiberCoaction k ((φ (generator k i)).coeff n) =
      AddMonoidAlgebra.single (Obstruction.fiberWeight i) ((φ (generator k i)).coeff n) := by
  let F : Frame (C k)[X] := (sourceFrame k).map φ.toRingHom
  have hx0 : quadricMap k (BundleCharts.qgen k 0) = a k * b k :=
    BundleCharts.baseMap_qgen k 0
  have hy0 : quadricMap k (BundleCharts.qgen k 1) = d k * c k :=
    BundleCharts.baseMap_qgen k 1
  have hz0 : quadricMap k (BundleCharts.qgen k 2) = d k * b k :=
    BundleCharts.baseMap_qgen k 2
  have hu0 : quadricMap k (BundleCharts.qgen k 3) = u k :=
    BundleCharts.baseMap_qgen k 3
  have hx : F.a * F.b = (β (BundleCharts.qgen k 0)).map (quadricMap k).toRingHom := by
    change φ (a k) * φ (b k) = _
    rw [← map_mul, ← hx0, hext]
  have hy : F.d * F.c = (β (BundleCharts.qgen k 1)).map (quadricMap k).toRingHom := by
    change φ (d k) * φ (c k) = _
    rw [← map_mul, ← hy0, hext]
  have hz : F.d * F.b = (β (BundleCharts.qgen k 2)).map (quadricMap k).toRingHom := by
    change φ (d k) * φ (b k) = _
    rw [← map_mul, ← hz0, hext]
  have hnormal : F.map Polynomial.constantCoeff = sourceFrame k := by
    apply Frame.ext
    · exact hidentity (a k)
    · exact hidentity (d k)
    · exact hidentity (b k)
    · exact hidentity (c k)
  have h := normalized_lift_coefficient_weights k F (β (BundleCharts.qgen k 0))
    (β (BundleCharts.qgen k 1)) (β (BundleCharts.qgen k 2)) hx hy hz hnormal n
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
  · change fiberCoaction k ((φ (u k)).coeff n) =
      AddMonoidAlgebra.single 0 ((φ (u k)).coeff n)
    rw [← hu0, hext]
    exact base_polynomial_coefficient_fixed k (β (BundleCharts.qgen k 3)) n

end StableCoordinate.DeterminantLiftWeights

end

end OAI
end
end

section
section
namespace OAI

/-!
# Differentiating a polynomial action commuting with fiber scaling

The manuscript's lifting argument obtains a polynomial additive action on the
line-bundle torsor which commutes with its multiplicative fiber scaling. This
file proves the coefficient-level implication: differentiation at parameter
zero preserves every integral fiber-weight space. The commutation hypothesis
is an equality of genuine ring maps into a two-parameter polynomial/Laurent
ring, not a hypothesis that the differentiated map already preserves weights.
-/

noncomputable section

namespace StableCoordinate.ActionWeightDerivative

open Polynomial

section Swap

variable {A : Type*} [CommSemiring A]

/-- Interchange the ordinary polynomial parameter and the Laurent parameter. -/
def swap : Polynomial (LaurentPolynomial A) →+* LaurentPolynomial (Polynomial A) :=
  Polynomial.eval₂RingHom (AddMonoidAlgebra.mapRingHom ℤ Polynomial.C)
    (AddMonoidAlgebra.single 0 Polynomial.X)

/-- The interchange map transposes the two coefficient indices. -/
theorem coeff_coeff_swap (p : Polynomial (LaurentPolynomial A)) (m : ℕ) (n : ℤ) :
    ((swap p).coeff n).coeff m = (p.coeff m).coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a =>
    simp only [swap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      AddMonoidAlgebra.single_pow, nsmul_zero, AddMonoidAlgebra.coeff_mul_single_zero,
      AddMonoidAlgebra.coeff_mapRingHom, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    split_ifs <;> simp_all

end Swap

section Commutation

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The parameter interchange respects an arbitrary coefficient algebra. -/
def swapAlgHom : Polynomial (LaurentPolynomial A) →ₐ[k] LaurentPolynomial (Polynomial A) where
  __ := swap
  commutes' r := by
    change swap (Polynomial.C (LaurentPolynomial.C (algebraMap k A r))) =
      LaurentPolynomial.C (Polynomial.C (algebraMap k A r))
    simp only [swap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change (AddMonoidAlgebra.mapRingHom ℤ Polynomial.C)
      (AddMonoidAlgebra.single 0 (algebraMap k A r)) =
      AddMonoidAlgebra.single 0 (Polynomial.C (algebraMap k A r))
    exact AddMonoidAlgebra.mapRingHom_single Polynomial.C 0 (algebraMap k A r)

/-- A polynomial family commutes with a Laurent weight coaction if the two
orders of applying their coefficient maps agree, after interchanging parameters. -/
def CommutesWithWeights (ρ : A →ₐ[k] LaurentPolynomial A)
    (α : A →ₐ[k] Polynomial A) : Prop :=
  ∀ a, swap (Polynomial.map ρ.toRingHom (α a)) =
    AddMonoidAlgebra.mapAlgHom ℤ α (ρ a)

/-- The two-parameter commutation identity can be read coefficient by coefficient. -/
theorem commute_coeff (ρ : A →ₐ[k] LaurentPolynomial A) (α : A →ₐ[k] Polynomial A)
    (hcomm : CommutesWithWeights ρ α) (a : A) (m : ℕ) (n : ℤ) :
    (ρ ((α a).coeff m)).coeff n = (α ((ρ a).coeff n)).coeff m := by
  have h := congrArg (fun p : LaurentPolynomial (Polynomial A) => (p.coeff n).coeff m)
    (hcomm a)
  simp only [coeff_coeff_swap, Polynomial.coeff_map,
    AddMonoidAlgebra.coeff_mapAlgHom] at h
  exact h

/-- Every parameter coefficient of an equivariant polynomial family preserves
an integral weight, including negative weights. -/
theorem coeff_preserves_weight (ρ : A →ₐ[k] LaurentPolynomial A)
    (α : A →ₐ[k] Polynomial A) (hcomm : CommutesWithWeights ρ α)
    {a : A} {n : ℤ} (ha : ρ a = AddMonoidAlgebra.single n a) (m : ℕ) :
    ρ ((α a).coeff m) = AddMonoidAlgebra.single n ((α a).coeff m) := by
  ext j
  rw [commute_coeff ρ α hcomm, ha]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp only [map_zero, Polynomial.coeff_zero]

/-- It suffices to check equivariance coefficientwise on a set of algebra
generators. This converts frame-coordinate weights into equivariance of the
whole lifted polynomial action. -/
theorem commutesWithWeights_of_generators {σ : Type*}
    (ρ : A →ₐ[k] LaurentPolynomial A) (α : A →ₐ[k] Polynomial A)
    (g : σ → A) (w : σ → ℤ) (hgen : Algebra.adjoin k (Set.range g) = ⊤)
    (hρ : ∀ i, ρ (g i) = AddMonoidAlgebra.single (w i) (g i))
    (hα : ∀ i m, ρ ((α (g i)).coeff m) =
      AddMonoidAlgebra.single (w i) ((α (g i)).coeff m)) :
    CommutesWithWeights ρ α := by
  let L : A →ₐ[k] LaurentPolynomial (Polynomial A) :=
    (swapAlgHom (k := k) (A := A)).comp ((Polynomial.mapAlgHom ρ).comp α)
  let R : A →ₐ[k] LaurentPolynomial (Polynomial A) :=
    (AddMonoidAlgebra.mapAlgHom ℤ α).comp ρ
  have heq : L = R := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro a ⟨i, rfl⟩
    apply LaurentPolynomial.ext
    intro n
    apply Polynomial.ext
    intro m
    change (((swap (Polynomial.map ρ.toRingHom (α (g i)))).coeff n).coeff m) = _
    rw [coeff_coeff_swap, Polynomial.coeff_map]
    change (ρ ((α (g i)).coeff m)).coeff n =
      ((AddMonoidAlgebra.mapAlgHom ℤ α (ρ (g i))).coeff n).coeff m
    rw [hα, hρ, AddMonoidAlgebra.mapAlgHom_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp only [Polynomial.coeff_zero]
  intro a
  exact DFunLike.congr_fun heq a

end Commutation

end StableCoordinate.ActionWeightDerivative

end

end OAI
end
end

section
section
namespace OAI

/-!
# The two actual integer gradings on the determinant hypersurface

The degrees are exactly the two rows in source equation `rig:gradings`.
Both gradings are constructed on `C = k[a,d,b,c,u]/(ac-bd-1)` by quotienting
weighted polynomial gradings.  In particular, negative auxiliary and fiber
degrees are retained.
-/

noncomputable section

namespace StableCoordinate.Obstruction

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- The weighted pieces on the five-variable polynomial presentation. -/
abbrev polynomialPiece (w : Fin 5 → ℤ) : ℤ → Submodule k (P k 5) :=
  MvPolynomial.weightedHomogeneousSubmodule k w

instance polynomialGrading (w : Fin 5 → ℤ) : GradedAlgebra (polynomialPiece k w) :=
  MvPolynomial.weightedGradedAlgebra k w

/-- The determinant relation is homogeneous whenever the products `ac` and
`bd` both have degree zero. -/
theorem determinantRelation_homogeneous (w : Fin 5 → ℤ)
    (hac : w 0 + w 3 = 0) (hbd : w 2 + w 1 = 0) :
    determinantRelation k ∈ polynomialPiece k w 0 := by
  have hac' : (X 0 * X 3 : P k 5) ∈ polynomialPiece k w 0 := by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    simpa only [hac] using
      (MvPolynomial.isWeightedHomogeneous_X k w 0).mul
        (MvPolynomial.isWeightedHomogeneous_X k w 3)
  have hbd' : (X 2 * X 1 : P k 5) ∈ polynomialPiece k w 0 := by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    simpa only [hbd] using
      (MvPolynomial.isWeightedHomogeneous_X k w 2).mul
        (MvPolynomial.isWeightedHomogeneous_X k w 1)
  exact (polynomialPiece k w 0).sub_mem ((polynomialPiece k w 0).sub_mem hac' hbd')
    (MvPolynomial.isWeightedHomogeneous_one k w)

/-- Thus the whole defining ideal is homogeneous, not just its displayed generator. -/
theorem idealC_homogeneous (w : Fin 5 → ℤ)
    (hac : w 0 + w 3 = 0) (hbd : w 2 + w 1 = 0) :
    (idealC k).IsHomogeneous (polynomialPiece k w) := by
  apply Ideal.homogeneous_span
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  exact ⟨0, determinantRelation_homogeneous k w hac hbd⟩

/-- The induced weighted pieces in the determinant quotient. -/
abbrev determinantPiece (w : Fin 5 → ℤ) : ℤ → Submodule k (C k) :=
  HomogeneousQuotient.piece (polynomialPiece k w) (idealC k)

/-- The quotient grading for any weight vector satisfying the two determinant constraints. -/
@[implicit_reducible]
def determinantGrading (w : Fin 5 → ℤ)
    (hac : w 0 + w 3 = 0) (hbd : w 2 + w 1 = 0) :
    GradedAlgebra (determinantPiece k w) :=
  HomogeneousQuotient.gradedAlgebra (polynomialPiece k w) (idealC k)
    (idealC_homogeneous k w hac hbd)

/-- Actual auxiliary homogeneous pieces: `deg(a,d,b,c,u) = (0,1,-1,0,1)`. -/
abbrev auxiliaryPiece : ℤ → Submodule k (C k) := determinantPiece k auxiliaryWeight
/-- Actual fiber-weight pieces: `wt(a,d,b,c,u) = (1,1,-1,-1,0)`. -/
abbrev fiberPiece : ℤ → Submodule k (C k) := determinantPiece k fiberWeight

instance auxiliaryGrading : GradedAlgebra (auxiliaryPiece k) :=
  determinantGrading k auxiliaryWeight (by decide) (by decide)

instance fiberGrading : GradedAlgebra (fiberPiece k) :=
  determinantGrading k fiberWeight (by decide) (by decide)

/-- Every generator has its assigned auxiliary degree. -/
theorem cX_mem_auxiliaryPiece (i : Fin 5) : cX k i ∈ auxiliaryPiece k (auxiliaryWeight i) :=
  HomogeneousQuotient.mk_mem_piece (polynomialPiece k auxiliaryWeight) (idealC k)
    (MvPolynomial.isWeightedHomogeneous_X k auxiliaryWeight i)

/-- Every generator has its assigned fiber weight. -/
theorem cX_mem_fiberPiece (i : Fin 5) : cX k i ∈ fiberPiece k (fiberWeight i) :=
  HomogeneousQuotient.mk_mem_piece (polynomialPiece k fiberWeight) (idealC k)
    (MvPolynomial.isWeightedHomogeneous_X k fiberWeight i)

/-- The degree-minus-one part of the obstruction polynomial. -/
def vLow : C k := cX k 0 ^ 3 * cX k 2
/-- The degree-two part of the obstruction polynomial. -/
def vHigh : C k := cX k 0 ^ 2 * cX k 4 ^ 2 - cX k 1 ^ 2

theorem v_eq_low_add_high : v k = vLow k + vHigh k := by
  simp only [v, vLow, vHigh, add_sub_assoc]

/-- The lower term of `v` has auxiliary degree minus one. -/
theorem vLow_mem_auxiliaryPiece : vLow k ∈ auxiliaryPiece k (-1) := by
  simpa [auxiliaryWeight, vLow] using
    SetLike.mul_mem_graded (SetLike.pow_mem_graded 3 (cX_mem_auxiliaryPiece k 0))
      (cX_mem_auxiliaryPiece k 2)

/-- The difference of squares in `v` has auxiliary degree two. -/
theorem vHigh_mem_auxiliaryPiece : vHigh k ∈ auxiliaryPiece k 2 := by
  have hau : cX k 0 ^ 2 * cX k 4 ^ 2 ∈ auxiliaryPiece k 2 := by
    simpa [auxiliaryWeight] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 (cX_mem_auxiliaryPiece k 0))
        (SetLike.pow_mem_graded 2 (cX_mem_auxiliaryPiece k 4))
  have hd : cX k 1 ^ 2 ∈ auxiliaryPiece k 2 := by
    simpa [auxiliaryWeight] using SetLike.pow_mem_graded 2 (cX_mem_auxiliaryPiece k 1)
  exact (auxiliaryPiece k 2).sub_mem hau hd

/-- Its auxiliary degree-two projection is exactly the source's difference of squares. -/
@[simp]
theorem auxiliary_proj_v_two :
    GradedAlgebra.proj (auxiliaryPiece k) 2 (v k) = vHigh k := by
  rw [v_eq_low_add_high, map_add]
  have hl : GradedAlgebra.proj (auxiliaryPiece k) 2 (vLow k) = 0 :=
    DirectSum.decompose_of_mem_ne (auxiliaryPiece k) (vLow_mem_auxiliaryPiece k) (by decide)
  have hh : GradedAlgebra.proj (auxiliaryPiece k) 2 (vHigh k) = vHigh k :=
    DirectSum.decompose_of_mem_same (auxiliaryPiece k) (vHigh_mem_auxiliaryPiece k)
  rw [hl, hh, zero_add]

/-- Auxiliary projections commute with passage to the quotient. -/
@[simp]
theorem auxiliary_proj_mk (n : ℤ) (p : P k 5) :
    GradedAlgebra.proj (auxiliaryPiece k) n (Ideal.Quotient.mk (idealC k) p) =
      Ideal.Quotient.mk (idealC k) (weightedHomogeneousComponent auxiliaryWeight n p) := by
  exact congrArg (Ideal.Quotient.mk (idealC k))
    (MvPolynomial.decompose'_apply k auxiliaryWeight p n)

/-- Fiber projections commute with passage to the quotient. -/
@[simp]
theorem fiber_proj_mk (n : ℤ) (p : P k 5) :
    GradedAlgebra.proj (fiberPiece k) n (Ideal.Quotient.mk (idealC k) p) =
      Ideal.Quotient.mk (idealC k) (weightedHomogeneousComponent fiberWeight n p) := by
  exact congrArg (Ideal.Quotient.mk (idealC k))
    (MvPolynomial.decompose'_apply k fiberWeight p n)

/-- Coefficientwise weighted projections for arbitrary weight vectors commute. -/
theorem weightedHomogeneousComponent_commute (w w' : Fin 5 → ℤ)
    (m n : ℤ) (p : P k 5) :
    weightedHomogeneousComponent w m (weightedHomogeneousComponent w' n p) =
      weightedHomogeneousComponent w' n (weightedHomogeneousComponent w m p) := by
  ext d
  by_cases hm : Finsupp.weight w d = m <;>
    by_cases hn : Finsupp.weight w' d = n <;>
      simp only [coeff_weightedHomogeneousComponent, hm, hn, ↓reduceIte]

/-- The fiber and auxiliary gradings are compatible on the actual quotient:
their homogeneous projection maps commute. -/
theorem auxiliary_fiber_proj_commute (m n : ℤ) (z : C k) :
    GradedAlgebra.proj (auxiliaryPiece k) m (GradedAlgebra.proj (fiberPiece k) n z) =
      GradedAlgebra.proj (fiberPiece k) n (GradedAlgebra.proj (auxiliaryPiece k) m z) := by
  refine Quotient.inductionOn' z ?_
  intro p
  change GradedAlgebra.proj (auxiliaryPiece k) m
      (GradedAlgebra.proj (fiberPiece k) n (Ideal.Quotient.mk (idealC k) p)) =
    GradedAlgebra.proj (fiberPiece k) n
      (GradedAlgebra.proj (auxiliaryPiece k) m (Ideal.Quotient.mk (idealC k) p))
  simp only [auxiliary_proj_mk, fiber_proj_mk]
  exact congrArg (Ideal.Quotient.mk (idealC k))
    (weightedHomogeneousComponent_commute k auxiliaryWeight fiberWeight m n p)

end StableCoordinate.Obstruction

end

end OAI
end
end

section
section
namespace OAI

/-!
# Final weight obstruction in the constructed determinant grading

This module connects the actual quotient grading to the Laurent proof of
negative-weight vanishing.  The two independently defined quotient-ring
interfaces are definitionally equal; no extra grading or injectivity
hypothesis is imposed here.
-/

namespace StableCoordinate
namespace DeterminantGradedObstruction

open DeterminantRing

variable (k : Type*) [CommRing k]

/-- A fiber-weight identity for the actual Laurent coaction is equivalent
to membership in the constructed graded piece.  This also gives the
converse needed after differentiating an equivariant additive action. -/
theorem mem_fiberPiece_iff_fiberCoaction {q : C k} (n : ℤ) :
    q ∈ Obstruction.fiberPiece k n ↔
      DeterminantWeights.fiberCoaction k q = AddMonoidAlgebra.single n q :=
  HomogeneousQuotientWeight.mem_piece_iff_coaction Obstruction.fiberWeight
    (relation k) (DeterminantWeights.relation_fiber_homogeneous k) n q

/-- An element of the actual fiber-weight piece of negative degree cannot
lie nontrivially in the polynomial subalgebra `k[a,d,u]`. -/
theorem eq_zero_of_mem_baseRange_of_mem_fiberPiece {q : C k}
    (hq : q ∈ (baseMap (k := k)).range) {n : ℤ} (hn : n < 0)
    (hg : q ∈ Obstruction.fiberPiece k n) : q = 0 :=
  DeterminantWeights.eq_zero_of_mem_baseRange_of_mem_homogeneous_piece k hq hn hg

/-- A source-style weight-preserving derivation has coefficient
`c*D(b)-b*D(c)` in fiber degree `-2`. -/
theorem coefficient_mem_fiberPiece_neg_two {r s : C k}
    (hr : r ∈ Obstruction.fiberPiece k (-1))
    (hs : s ∈ Obstruction.fiberPiece k (-1)) :
    c k * r - b k * s ∈ Obstruction.fiberPiece k (-2) := by
  have hc : c k ∈ Obstruction.fiberPiece k (-1) := by
    change Obstruction.cX k 3 ∈ Obstruction.fiberPiece k (-1)
    simpa [Obstruction.fiberWeight] using Obstruction.cX_mem_fiberPiece k 3
  have hb : b k ∈ Obstruction.fiberPiece k (-1) := by
    change Obstruction.cX k 2 ∈ Obstruction.fiberPiece k (-1)
    simpa [Obstruction.fiberWeight] using Obstruction.cX_mem_fiberPiece k 2
  have hcr : c k * r ∈ Obstruction.fiberPiece k (-2) := by
    exact SetLike.mul_mem_graded (R := Obstruction.C k) hc hr
  have hbs : b k * s ∈ Obstruction.fiberPiece k (-2) := by
    exact SetLike.mul_mem_graded (R := Obstruction.C k) hb hs
  exact (Obstruction.fiberPiece k (-2)).sub_mem hcr hbs

/-- The precise contradiction endpoint for the rigidity coefficient,
without introducing a homogeneous-polynomial representative premise. -/
theorem coefficient_eq_zero_of_mem_baseRange
    {r s : C k} (hr : r ∈ Obstruction.fiberPiece k (-1))
    (hs : s ∈ Obstruction.fiberPiece k (-1))
    (hq : c k * r - b k * s ∈ (baseMap (k := k)).range) :
    c k * r - b k * s = 0 := by
  exact eq_zero_of_mem_baseRange_of_mem_fiberPiece k hq (by norm_num)
    (coefficient_mem_fiberPiece_neg_two k hr hs)

end DeterminantGradedObstruction
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# The differentiated lifted action preserves the actual fiber grading

This is the last interface in the manuscript's Proposition `prop:lift`.
Once a normalized frame lift supplies the five coordinate coefficient laws,
this file proves equivariance of its entire algebra homomorphism and hence
preservation of every actual fiber-weight submodule after differentiation.
The five identities are consumed as construction outputs, not as additional
assumptions of the principal target; existence of the lifted action is separate.
-/

namespace StableCoordinate.DeterminantActionWeights

open MvPolynomial
open DeterminantRing
open ActionWeightDerivative

noncomputable section

variable (k : Type*) [CommRing k]

/-- The actual five quotient generators generate the determinant algebra. -/
theorem generator_adjoin_eq_top :
    Algebra.adjoin k (Set.range (generator k)) = ⊤ := by
  have hm : aeval (generator k) = mk k := by
    ext i
    simp [generator]
  rw [← MvPolynomial.aeval_range, hm, AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective

/-- Coordinatewise coefficient weights imply full equivariance of the actual
polynomial algebra homomorphism on the determinant quotient. -/
theorem commutesWithWeights_of_generator_coefficients
    (α : C k →ₐ[k] Polynomial (C k))
    (hα : ∀ (i : Fin 5) (m : ℕ),
      DeterminantWeights.fiberCoaction k ((α (generator k i)).coeff m) =
        AddMonoidAlgebra.single (Obstruction.fiberWeight i)
          ((α (generator k i)).coeff m)) :
    CommutesWithWeights (DeterminantWeights.fiberCoaction k) α :=
  commutesWithWeights_of_generators (DeterminantWeights.fiberCoaction k) α
    (generator k) Obstruction.fiberWeight (generator_adjoin_eq_top k)
    (DeterminantWeights.fiberCoaction_generator k) hα

/-- Every coefficient of the lifted polynomial family preserves every piece
of the *constructed* fiber grading, not only the five generator weights. -/
theorem coefficient_preserves_fiberPiece
    (α : C k →ₐ[k] Polynomial (C k))
    (hα : ∀ (i : Fin 5) (m : ℕ),
      DeterminantWeights.fiberCoaction k ((α (generator k i)).coeff m) =
        AddMonoidAlgebra.single (Obstruction.fiberWeight i)
          ((α (generator k i)).coeff m))
    {n : ℤ} {q : C k} (hq : q ∈ Obstruction.fiberPiece k n) (m : ℕ) :
    (α q).coeff m ∈ Obstruction.fiberPiece k n := by
  apply (DeterminantGradedObstruction.mem_fiberPiece_iff_fiberCoaction k n).mpr
  apply coeff_preserves_weight (DeterminantWeights.fiberCoaction k) α
    (commutesWithWeights_of_generator_coefficients k α hα)
  exact (DeterminantGradedObstruction.mem_fiberPiece_iff_fiberCoaction k n).mp hq

/-- Differentiation of the actual lifted polynomial family preserves the
fiber grading required in the rigidity theorem. -/
theorem derivation_preserves_fiberPiece
    (α : C k →ₐ[k] Polynomial (C k))
    (hα : ∀ (i : Fin 5) (m : ℕ),
      DeterminantWeights.fiberCoaction k ((α (generator k i)).coeff m) =
        AddMonoidAlgebra.single (Obstruction.fiberWeight i)
          ((α (generator k i)).coeff m))
    (D : Derivation k (C k) (C k)) (hD : ∀ q, D q = (α q).coeff 1) :
    ∀ (n : ℤ) (q : C k), q ∈ Obstruction.fiberPiece k n →
      D q ∈ Obstruction.fiberPiece k n := by
  intro n q hq
  rw [hD]
  exact coefficient_preserves_fiberPiece k α hα hq 1

end
end StableCoordinate.DeterminantActionWeights

end OAI
end
end

section
section
namespace OAI

/-!
# Polynomial exponentials of locally nilpotent derivations

The exponential of a locally nilpotent derivation in characteristic zero is
an actual polynomial algebra homomorphism, not a formal power series.  This
is the forward algebraic interface for the additive-action step in Section 4.
-/

noncomputable section

namespace StableCoordinate.LNDExponential

open Function Polynomial Finset

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The factorially divided `n`th iterate of a derivation. -/
def dividedIterate (D : Derivation k A A) (a : A) (n : ℕ) : A :=
  ((n.factorial : k)⁻¹) • (D : A → A)^[n] a

lemma dividedIterate_finiteSupport (D : Derivation k A A)
    (hD : IsLocallyNilpotent D) (a : A) :
    (Function.support (dividedIterate D a)).Finite := by
  obtain ⟨N, hN⟩ := hD a
  apply (Set.finite_Iio N).subset
  intro n hn
  by_contra h
  have hz := derivation_iterate_eq_zero_of_le D hN (Nat.le_of_not_gt h)
  exact hn (by simp [dividedIterate, hz])

/-- A finite-support construction of `exp(T D)(a)`. -/
def polynomial (D : Derivation k A A) (hD : IsLocallyNilpotent D) (a : A) : A[X] :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (dividedIterate D a) (dividedIterate_finiteSupport D hD a)))

@[simp]
lemma coeff_polynomial (D : Derivation k A A) (hD : IsLocallyNilpotent D)
    (a : A) (n : ℕ) :
    (polynomial D hD a).coeff n = ((n.factorial : k)⁻¹) • (D : A → A)^[n] a := rfl

lemma iterate_smul (D : Derivation k A A) (n : ℕ) (c : k) (a : A) :
    (D : A → A)^[n] (c • a) = c • (D : A → A)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Derivation.map_smul]

lemma polynomial_add (D : Derivation k A A) (hD : IsLocallyNilpotent D) (a b : A) :
    polynomial D hD (a + b) = polynomial D hD a + polynomial D hD b := by
  ext n
  simp [smul_add]

lemma polynomial_smul (D : Derivation k A A) (hD : IsLocallyNilpotent D)
    (c : k) (a : A) : polynomial D hD (c • a) = c • polynomial D hD a := by
  ext n
  rw [coeff_polynomial, Polynomial.coeff_smul, coeff_polynomial, iterate_smul, smul_comm]

lemma polynomial_one (D : Derivation k A A) (hD : IsLocallyNilpotent D) :
    polynomial D hD 1 = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hzero : (D : A → A)^[n + 1] 1 = 0 :=
      derivation_iterate_eq_zero_of_le D (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (by omega)
    simp [hzero, Polynomial.coeff_one]

variable [CharZero k]

lemma inverse_factorial_mul_choose (i j : ℕ) :
    ((i + j).factorial : k)⁻¹ * ((i + j).choose i : k) =
      (i.factorial : k)⁻¹ * (j.factorial : k)⁻¹ := by
  rw [Nat.cast_add_choose]
  have hi : (i.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hj : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hij : ((i+j).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

lemma dividedIterate_mul (D : Derivation k A A) (n : ℕ) (a b : A) :
    ((n.factorial : k)⁻¹) • (D : A → A)^[n] (a * b) =
    ∑ ij ∈ antidiagonal n,
      (((ij.1.factorial : k)⁻¹) • (D : A → A)^[ij.1] a) *
      (((ij.2.factorial : k)⁻¹) • (D : A → A)^[ij.2] b) := by
  rw [derivation_iterate_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  have hn : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  subst n
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inverse_factorial_mul_choose]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm ((i.factorial : k)⁻¹)]

lemma polynomial_mul (D : Derivation k A A) (hD : IsLocallyNilpotent D) (a b : A) :
    polynomial D hD (a * b) = polynomial D hD a * polynomial D hD b := by
  ext n
  simpa only [coeff_polynomial, Polynomial.coeff_mul] using dividedIterate_mul D n a b

/-- The polynomial exponential is a coefficient-field algebra homomorphism. -/
def exponential (D : Derivation k A A) (hD : IsLocallyNilpotent D) : A →ₐ[k] A[X] where
  toFun := polynomial D hD
  map_one' := polynomial_one D hD
  map_mul' := polynomial_mul D hD
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' := polynomial_add D hD
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, polynomial_smul, polynomial_one]
    exact (Algebra.algebraMap_eq_smul_one c).symm

@[simp]
lemma coeff_exponential (D : Derivation k A A) (hD : IsLocallyNilpotent D)
    (a : A) (n : ℕ) :
    (exponential D hD a).coeff n = ((n.factorial : k)⁻¹) • (D : A → A)^[n] a :=
  coeff_polynomial D hD a n

@[simp]
lemma coeff_exponential_zero (D : Derivation k A A) (hD : IsLocallyNilpotent D) (a : A) :
    (exponential D hD a).coeff 0 = a := by simp

@[simp]
lemma coeff_exponential_one (D : Derivation k A A) (hD : IsLocallyNilpotent D) (a : A) :
    (exponential D hD a).coeff 1 = D a := by simp

end StableCoordinate.LNDExponential

end

end OAI
end
end

section
section
namespace OAI

/-!
# Polynomial additive actions: invariants and scalar automorphisms

Additional interfaces for the genuine two-parameter polynomial coaction from
`CoactionLND`: coefficient-law construction, scalar specializations as algebra
automorphisms, pointwise invariants, and characteristic-zero uniqueness.
-/

noncomputable section
namespace StableCoordinate.CoactionLND.PolynomialAdditiveAction
open Polynomial
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Construct an additive algebraic action from the coefficient identities of
the actual two-parameter additive group law. -/
def ofCoeffLaw (φ : A →ₐ[k] A[X])
    (hzero : ∀ a, (φ a).coeff 0 = a)
    (hadd : ∀ a m n, (φ ((φ a).coeff n)).coeff m =
      (m + n).choose m • (φ a).coeff (m + n)) : PolynomialAdditiveAction k A where
  toAlgHom := φ
  identity := hzero
  coassoc a := by
    ext n m
    rw [coeff_map, coeff_universal_translate, hasseDeriv_coeff]
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Nat.choose_symm_add, nsmul_eq_mul] using hadd a m n

section Specialization

/-- Evaluate the additive action at a scalar parameter. -/
noncomputable def specialize (ρ : PolynomialAdditiveAction k A) (t : k) : A →ₐ[k] A :=
  (Polynomial.eval₂AlgHom (AlgHom.id k A) (algebraMap k A t)
    (fun _ => Commute.all _ _)).comp ρ.toAlgHom

@[simp] theorem specialize_apply (ρ : PolynomialAdditiveAction k A) (t : k) (a : A) :
    ρ.specialize t a = (ρ.toAlgHom a).eval (algebraMap k A t) := by
  simp [specialize, Polynomial.eval₂AlgHom_apply]

/-- Applying a scalar specialization to coefficients translates the action
parameter by that scalar. -/
theorem map_specialize (ρ : PolynomialAdditiveAction k A) (t : k) (a : A) :
    (ρ.toAlgHom a).map (ρ.specialize t).toRingHom =
      taylor (algebraMap k A t) (ρ.toAlgHom a) := by
  have he : (Polynomial.evalRingHom (algebraMap k A t)).comp
      ρ.toAlgHom.toRingHom = (ρ.specialize t).toRingHom := by
    ext b
    simp [specialize_apply]
  have hc : (Polynomial.evalRingHom (algebraMap k A t)).comp
      (C : A →+* A[X]) = RingHom.id A := by
    ext b
    simp
  have h := congrArg (Polynomial.map (Polynomial.evalRingHom (algebraMap k A t)))
    (ρ.coassoc a)
  simpa only [map_map, he, map_taylor, coe_evalRingHom, eval_X, hc, map_id] using h

@[simp] theorem specialize_zero (ρ : PolynomialAdditiveAction k A) (a : A) :
    ρ.specialize 0 a = a := by
  simp [specialize_apply, ← coeff_zero_eq_eval_zero, ρ.identity]

/-- The two-parameter polynomial group law specializes to the group law on
algebra automorphisms. -/
theorem specialize_add (ρ : PolynomialAdditiveAction k A) (s t : k) (a : A) :
    ρ.specialize s (ρ.specialize t a) = ρ.specialize (s + t) a := by
  have h := Polynomial.eval_map_apply (ρ.specialize s).toRingHom
    (p := ρ.toAlgHom a) (algebraMap k A t)
  rw [ρ.map_specialize, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.commutes, taylor_eval] at h
  simpa only [specialize_apply, map_add, add_comm] using h.symm

/-- An algebraic additive coaction gives genuine algebra automorphisms at
all scalar parameters, with inverse parameter `-t`. -/
noncomputable def specializeEquiv (ρ : PolynomialAdditiveAction k A) (t : k) : A ≃ₐ[k] A :=
  AlgEquiv.ofAlgHom (ρ.specialize t) (ρ.specialize (-t))
    (by
      ext a
      change ρ.specialize t (ρ.specialize (-t) a) = a
      rw [ρ.specialize_add, add_neg_cancel, ρ.specialize_zero])
    (by
      ext a
      change ρ.specialize (-t) (ρ.specialize t a) = a
      rw [ρ.specialize_add, neg_add_cancel, ρ.specialize_zero])

@[simp] theorem specializeEquiv_apply (ρ : PolynomialAdditiveAction k A) (t : k) (a : A) :
    ρ.specializeEquiv t a = ρ.specialize t a := rfl

end Specialization

section Invariants

variable [IsDomain A] [CharZero A]

end Invariants

end StableCoordinate.CoactionLND.PolynomialAdditiveAction

end

end OAI
end
end

section
section
namespace OAI

/-!
# Additive group law for the polynomial exponential of a derivation

For any polynomial algebra map whose coefficients are the factorially divided
iterates of a derivation, this file proves the iterative coefficient law. The
construction of the polynomial map from local nilpotence is kept separate.
-/

noncomputable section

namespace StableCoordinate.LNDExponentialLaw

open Polynomial

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

omit [CharZero k] in
lemma iterate_smul (D : Derivation k A A) (n : ℕ) (r : k) (a : A) :
    ((D : A → A)^[n]) (r • a) = r • ((D : A → A)^[n]) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact D.toLinearMap.map_smul r _

lemma inv_factorial_mul_inv_factorial (n m : ℕ) :
    (n.factorial : k)⁻¹ * (m.factorial : k)⁻¹ =
      ((n + m).choose n : k) * ((n + m).factorial : k)⁻¹ := by
  have hn : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm : ((n + m).factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
  rw [Nat.cast_add_choose]
  field_simp

/-- The coefficient law of the additive group, derived from divided iterates. -/
theorem coefficient_iterative
    (D : Derivation k A A) (E : A →ₐ[k] A[X])
    (hE : ∀ a n, (E a).coeff n = (n.factorial : k)⁻¹ • ((D : A → A)^[n]) a)
    (a : A) (n m : ℕ) :
    (E ((E a).coeff m)).coeff n =
      (n + m).choose n • (E a).coeff (n + m) := by
  simp only [hE, iterate_smul, smul_smul]
  rw [← Function.iterate_add_apply]
  rw [inv_factorial_mul_inv_factorial]
  rw [mul_smul]
  exact Nat.cast_smul_eq_nsmul k _ _

end StableCoordinate.LNDExponentialLaw

end

end OAI
end
end

section
section
namespace OAI

/-!
# The algebraic additive action of a locally nilpotent derivation

This file combines the finite polynomial exponential with its proved additive
group law. It constructs an actual polynomial coaction from any locally
nilpotent derivation in characteristic zero and proves both round-trip laws.
-/

noncomputable section

namespace StableCoordinate

open Polynomial
open CoactionLND (PolynomialAdditiveAction)

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The algebraic additive action corresponding to a locally nilpotent derivation. -/
def exponentialAction (D : Derivation k A A) (hD : IsLocallyNilpotent D) :
    PolynomialAdditiveAction k A :=
  PolynomialAdditiveAction.ofCoeffLaw (LNDExponential.exponential D hD)
    (LNDExponential.coeff_exponential_zero D hD)
    (LNDExponentialLaw.coefficient_iterative D
      (LNDExponential.exponential D hD) (LNDExponential.coeff_exponential D hD))

@[simp] theorem exponentialAction_toAlgHom
    (D : Derivation k A A) (hD : IsLocallyNilpotent D) :
    (exponentialAction D hD).toAlgHom = LNDExponential.exponential D hD := rfl

/-- Differentiating the exponential algebraic action recovers the derivation. -/
@[simp] theorem exponentialAction_derivation
    (D : Derivation k A A) (hD : IsLocallyNilpotent D) :
    (exponentialAction D hD).derivation = D := by
  ext a
  exact LNDExponential.coeff_exponential_one D hD a

section Naturality
variable {B : Type*} [CommRing B] [Algebra k B]

end Naturality

end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# Explicit global principalization in the quadric bundle

This module gives polynomial identities, valid in every commutative ring,
for the principalization in source Section 4, Lemma `bun:principalization`.
Unlike the source proof, the argument uses an explicit global Bezout identity
and requires neither localization nor prime-spectrum gluing.
-/

namespace StableCoordinate.Bundle

variable {R : Type*} [CommRing R]

/-- Pullback of the source element `s_B` under `x = ab`, `y = dc`. -/
def s (a d b c u : R) : R := d * c - (a * b) * (a * b + u ^ 2)

/-- First generator of the pulled-back distinguished ideal. -/
def f₀ (a d b c u : R) : R := a * b - s a d b c u ^ 2 + u ^ 2

/-- Second generator of the pulled-back distinguished ideal. -/
def g₀ (a d b c u : R) : R := d * b - s a d b c u * (a * b)

/-- The global generator of the pulled-back ideal. -/
def v (a d b u : R) : R := a ^ 3 * b + a ^ 2 * u ^ 2 - d ^ 2

/-- First coefficient in the global Bezout relation. -/
def coeffA (a d b : R) : R := a ^ 2 * (1 - 2 * b * d)

/-- Second coefficient in the global Bezout relation. -/
def coeffB (a d b u : R) : R :=
  coeffA a d b * (a * b + u ^ 2) + d ^ 2 * (3 + 2 * b * d)

theorem g₀_factor (a d b c u : R) (h : a * c - b * d = 1) :
    g₀ a d b c u = b ^ 2 * v a d b u := by
  unfold g₀ s v
  linear_combination -(b * d) * h

theorem f₀_factor (a d b c u : R) (h : a * c - b * d = 1) :
    f₀ a d b c u = (c ^ 2 - b ^ 2 * (a * b + u ^ 2)) * v a d b u := by
  unfold f₀ s v
  linear_combination -((a * b + u ^ 2) * (a * c - b * d + 1)) * h

theorem coefficients_bezout (a d b c u : R) (h : a * c - b * d = 1) :
    coeffA a d b * (c ^ 2 - b ^ 2 * (a * b + u ^ 2)) +
      coeffB a d b u * b ^ 2 = 1 := by
  unfold coeffB coeffA
  linear_combination (1 - 2 * b * d) * (a * c + b * d + 1) * h

theorem generator_bezout (a d b c u : R) (h : a * c - b * d = 1) :
    coeffA a d b * f₀ a d b c u + coeffB a d b u * g₀ a d b c u =
      v a d b u := by
  rw [f₀_factor a d b c u h, g₀_factor a d b c u h]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, coefficients_bezout a d b c u h, one_mul]

/-- The exact global principalization claimed in Section 4. -/
theorem principalization (a d b c u : R) (h : a * c - b * d = 1) :
    Ideal.span ({f₀ a d b c u, g₀ a d b c u} : Set R) =
      Ideal.span ({v a d b u} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.2
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · apply Ideal.mem_span_singleton.2
      exact ⟨c ^ 2 - b ^ 2 * (a * b + u ^ 2), by
        rw [f₀_factor a d b c u h, mul_comm]⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      apply Ideal.mem_span_singleton.2
      exact ⟨b ^ 2, by rw [g₀_factor a d b c u h, mul_comm]⟩
  · apply Ideal.span_le.2
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Ideal.mem_span_pair.2
      ⟨coeffA a d b, coeffB a d b u, generator_bezout a d b c u h⟩

end StableCoordinate.Bundle

end OAI
end
end

section
section
namespace OAI

/-!
# Principalization and invariant transport in the exact obstruction rings

The generic polynomial identity proved in `BundlePrincipalization` is instantiated
here in the source's actual rings `B` and `C`, through the injective two-chart
base map.  The final lemmas prove the last step of source Proposition `prop:lift`:
once an actual locally nilpotent extension has been constructed, a nonzero
invariant in the source ideal forces it to annihilate `v`.
-/

namespace StableCoordinate.Obstruction

variable (k : Type*) [CommRing k]

/-- Evaluation at an actual determinant-one matrix supplies a scalar retraction. -/
noncomputable def determinantBasepoint : C k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (idealC k) (MvPolynomial.aeval ![1, 0, 0, 1, 0]) (by
    intro p hp
    have hs : idealC k ≤ RingHom.ker
        (MvPolynomial.aeval ![(1 : k), 0, 0, 1, 0]).toRingHom := by
      rw [idealC, Ideal.span_singleton_le_iff_mem]
      simp [RingHom.mem_ker, determinantRelation]
    exact hs hp)

/-- The determinant coordinate ring inherits characteristic zero from its
coefficient ring; this is proved using the displayed scalar retraction. -/
instance determinantCharZero [CharZero k] : CharZero (C k) where
  cast_injective n m h := by
    have hh := congrArg (determinantBasepoint k) h
    simpa only [map_natCast, Nat.cast_inj] using hh

/-- The source's injective map `B → C`, with the canonical obstruction-ring API. -/
noncomputable abbrev baseMap : B k →ₐ[k] C k := BundleCharts.baseMap k

@[simp] theorem baseMap_bX (i : Fin 4) :
    baseMap k (bX k i) =
      ![cX k 0 * cX k 2, cX k 1 * cX k 3, cX k 1 * cX k 2, cX k 4] i :=
  BundleCharts.baseMap_qgen k i

/-- Injectivity is proved by two explicit local sections, not assumed. -/
theorem baseMap_injective : Function.Injective (baseMap k) :=
  BundleCharts.baseMap_injective k

@[simp] theorem baseMap_sB :
    baseMap k (sB k) = Bundle.s (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4) := by
  simp [sB, Bundle.s]

@[simp] theorem baseMap_f0 :
    baseMap k (f0 k) = Bundle.f₀ (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4) := by
  simp [f0, Bundle.f₀]

@[simp] theorem baseMap_g0 :
    baseMap k (g0 k) = Bundle.g₀ (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4) := by
  simp [g0, Bundle.g₀]

/-- Exact source principalization: the extended ideal `IC` is `(v)`. -/
theorem map_I_eq_span_v :
    Ideal.map (baseMap k).toRingHom (I k) = Ideal.span ({v k} : Set (C k)) := by
  rw [I, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  change Ideal.span ({baseMap k (f0 k), baseMap k (g0 k)} : Set (C k)) = _
  rw [baseMap_f0, baseMap_g0]
  exact Bundle.principalization (cX k 0) (cX k 1) (cX k 2) (cX k 3) (cX k 4)
    (sub_eq_zero.mp (c_relation k))

/-- Every element of the distinguished ideal admits the required factorization
in the total ring, with its actual image under the base map. -/
theorem baseMap_factor_of_mem_I {h : B k} (hh : h ∈ I k) :
    ∃ q : C k, baseMap k h = v k * q := by
  have hm : baseMap k h ∈ Ideal.map (baseMap k).toRingHom (I k) :=
    Ideal.mem_map_of_mem _ hh
  rw [map_I_eq_span_v, Ideal.mem_span_singleton] at hm
  exact hm

section Derivations

variable {k}
variable (D : Derivation k (B k) (B k)) (D' : Derivation k (C k) (C k))

/-- An actual extension of a nonzero derivation remains nonzero because the
source ring embeds in the total ring. -/
theorem extension_ne_zero
    (hD : D ≠ 0) (hExt : ∀ b, D' (baseMap k b) = baseMap k (D b)) : D' ≠ 0 := by
  intro hD'
  apply hD
  ext b
  apply baseMap_injective k
  change baseMap k (D b) = baseMap k 0
  rw [map_zero, ← hExt, hD', Derivation.zero_apply]

variable [IsDomain (C k)] [CharZero k]

/-- The principalized invariant is fixed by any actual locally nilpotent lift.
This is the final factorial-closure argument of source `prop:lift`. -/
theorem extension_annihilates_v
    (hLND : StableCoordinate.IsLocallyNilpotent D')
    (hExt : ∀ b, D' (baseMap k b) = baseMap k (D b))
    {h : B k} (hh : h ∈ I k) (h0 : h ≠ 0) (hFix : D h = 0) : D' (v k) = 0 := by
  obtain ⟨q, hq⟩ := baseMap_factor_of_mem_I k hh
  have hmap : baseMap k h ≠ 0 := by
    intro hz
    apply h0
    exact baseMap_injective k (by simpa using hz)
  have hprod : v k * q ≠ 0 := by rwa [← hq]
  have hv : v k ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hq0 : q ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hFixed : D' (v k * q) = 0 := by rw [← hq, hExt, hFix, map_zero]
  exact (StableCoordinate.lnd_factorial_closure D' hLND hv hq0 hFixed).1

/-- The two conclusions used by rigidity after constructing the lifted action. -/
theorem extension_nonzero_and_annihilates_v
    (hD : D ≠ 0) (hLND : StableCoordinate.IsLocallyNilpotent D')
    (hExt : ∀ b, D' (baseMap k b) = baseMap k (D b))
    (hInv : ∃ h : B k, h ∈ I k ∧ h ≠ 0 ∧ D h = 0) :
    D' ≠ 0 ∧ D' (v k) = 0 := by
  obtain ⟨h, hh, h0, hFix⟩ := hInv
  exact ⟨extension_ne_zero D D' hD hExt,
    extension_annihilates_v D D' hLND hExt hh h0 hFix⟩

end Derivations

end StableCoordinate.Obstruction

end OAI
end
end

section
section
namespace OAI

/-!
# The actual weight-preserving locally nilpotent lift

This file completes source Proposition `prop:lift` for the exact rings `B` and
`C`.  There is no assumed action lift or line-bundle trivialization: the genuine
UFD structure of `C[T]` gives a determinant frame, its constant-unit
normalization gives a polynomial family, and normalized-frame uniqueness proves
the additive group law.  A second use of uniqueness proves fiber-scaling
equivariance.  Differentiation therefore gives a locally nilpotent derivation
that extends the given one and preserves the actual constructed fiber grading.

Finally, injectivity of `B → C`, the identity `IC = (v)`, and factorial closure
of an LND kernel transport a nonzero invariant in `I` to the condition `D(v)=0`.
All intermediate existence and equivariance interfaces are discharged here.
-/

noncomputable section

namespace StableCoordinate.Obstruction

open CoactionLND

variable {k : Type*} [Field k]

/-- The actual additive action on the determinant ring lifting a given action
on the quadric ring.  Its group law is a theorem of normalized-frame uniqueness. -/
def liftedAdditiveAction (α : PolynomialAdditiveAction k (B k)) :
    PolynomialAdditiveAction k (C k) :=
  FrameLiftCoassoc.actionOfNormalizedExtension α
    (NormalizedDeterminantLift.liftHom α)
    (NormalizedDeterminantLift.liftHom_identity α)
    (NormalizedDeterminantLift.liftHom_baseMap α)

@[simp] theorem liftedAdditiveAction_toAlgHom
    (α : PolynomialAdditiveAction k (B k)) :
    (liftedAdditiveAction α).toAlgHom = NormalizedDeterminantLift.liftHom α := rfl

/-- The constructed action is equivariant for the actual injective base map. -/
theorem liftedAdditiveAction_baseMap (α : PolynomialAdditiveAction k (B k))
    (b : B k) :
    (liftedAdditiveAction α).toAlgHom (baseMap k b) =
      (α.toAlgHom b).map (baseMap k).toRingHom :=
  NormalizedDeterminantLift.liftHom_baseMap α b

/-- Differentiation of the constructed action preserves every actual fiber
weight submodule.  The five coefficient laws are proved, not hypothesized. -/
theorem liftedAdditiveAction_derivation_preserves_fiberPiece
    (α : PolynomialAdditiveAction k (B k)) :
    ∀ (n : ℤ) (q : C k), q ∈ fiberPiece k n →
      (liftedAdditiveAction α).derivation q ∈ fiberPiece k n := by
  apply DeterminantActionWeights.derivation_preserves_fiberPiece k
    (NormalizedDeterminantLift.liftHom α)
  · exact DeterminantLiftWeights.generator_coefficient_weights_of_normalized_lift k
      (NormalizedDeterminantLift.liftHom α) α.toAlgHom
      (NormalizedDeterminantLift.liftHom_baseMap α)
      (NormalizedDeterminantLift.liftHom_identity α)
  · intro q
    rfl

variable [CharZero k]

/-- Every locally nilpotent derivation on the exact base quadric admits an
actual locally nilpotent extension preserving the source's fiber grading.
This is the unconditional existence part of source Proposition `prop:lift`. -/
theorem exists_weight_preserving_lnd_lift
    (E : Derivation k (B k) (B k)) (hE : IsLocallyNilpotent E) :
    ∃ D : Derivation k (C k) (C k), IsLocallyNilpotent D ∧
      (∀ b, D (baseMap k b) = baseMap k (E b)) ∧
      (∀ (n : ℤ) (q : C k), q ∈ fiberPiece k n → D q ∈ fiberPiece k n) := by
  let α := exponentialAction E hE
  let β := liftedAdditiveAction α
  refine ⟨β.derivation, β.locallyNilpotent, ?_,
    liftedAdditiveAction_derivation_preserves_fiberPiece α⟩
  intro b
  have h := α.derivation_naturality β (baseMap k)
    (liftedAdditiveAction_baseMap α) b
  simpa only [α, exponentialAction_derivation] using h

/-- Full source lift proposition, retaining the extension equation as well as
the nonzero invariant and grading conclusions required by rigidity. -/
theorem lift_invariant
    (E : Derivation k (B k) (B k)) (hE : IsLocallyNilpotent E) (hE0 : E ≠ 0)
    (hInv : ∃ h : B k, h ∈ I k ∧ h ≠ 0 ∧ E h = 0) :
    ∃ D : Derivation k (C k) (C k), IsLocallyNilpotent D ∧ D ≠ 0 ∧
      (∀ b, D (baseMap k b) = baseMap k (E b)) ∧
      (∀ (n : ℤ) (q : C k), q ∈ fiberPiece k n → D q ∈ fiberPiece k n) ∧
      D (v k) = 0 := by
  obtain ⟨D, hD, hExt, hWeight⟩ := exists_weight_preserving_lnd_lift E hE
  obtain ⟨hD0, hv⟩ := extension_nonzero_and_annihilates_v E D hE0 hD hExt hInv
  exact ⟨D, hD, hD0, hExt, hWeight, hv⟩

/-- The precise existence conclusion needed by the final weight contradiction. -/
theorem exists_nonzero_weight_preserving_lnd_killing_v
    (E : Derivation k (B k) (B k)) (hE : IsLocallyNilpotent E) (hE0 : E ≠ 0)
    (hInv : ∃ h : B k, h ∈ I k ∧ h ≠ 0 ∧ E h = 0) :
    ∃ D : Derivation k (C k) (C k), D ≠ 0 ∧ IsLocallyNilpotent D ∧
      (∀ (n : ℤ) (q : C k), q ∈ fiberPiece k n → D q ∈ fiberPiece k n) ∧
      D (v k) = 0 := by
  obtain ⟨D, hD, hD0, _, hWeight, hv⟩ := lift_invariant E hE hE0 hInv
  exact ⟨D, hD0, hD, hWeight, hv⟩

end StableCoordinate.Obstruction

end

end OAI
end
end

section
section
namespace OAI

/-!
# Concrete nonvanishing certificates in the determinant quotient

These elementary evaluations verify the nonzero factors used to split the
highest auxiliary part of `v`, without assuming the unproved headline.
-/

noncomputable section

namespace StableCoordinate.Obstruction

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- Evaluate the determinant quotient at any point satisfying its defining relation. -/
def determinantEval (point : Fin 5 → k)
    (hp : point 0 * point 3 - point 2 * point 1 - 1 = 0) : C k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (idealC k) (MvPolynomial.aeval point) (by
    intro p hp'
    have hker : idealC k ≤ RingHom.ker (MvPolynomial.aeval point) := by
      apply Ideal.span_le.mpr
      intro q hq
      rcases Set.mem_singleton_iff.mp hq with rfl
      exact RingHom.mem_ker.mpr (by simpa [determinantRelation] using hp)
    exact hker hp')

@[simp]
theorem determinantEval_cX (point : Fin 5 → k)
    (hp : point 0 * point 3 - point 2 * point 1 - 1 = 0) (i : Fin 5) :
    determinantEval k point hp (cX k i) = point i := by
  change (aeval point) (X i) = point i
  simp

/-- A specific point where the top auxiliary part and both of its factors are one. -/
def highTestPoint : Fin 5 → k := ![1, 0, 0, 1, 1]

/-- The test point does lie on the determinant hypersurface. -/
theorem highTestPoint_relation :
    highTestPoint k 0 * highTestPoint k 3 - highTestPoint k 2 * highTestPoint k 1 - 1 = 0 := by
  simp [highTestPoint]

/-- The associated evaluation is an actual algebra homomorphism. -/
def highTestEval : C k →ₐ[k] k := determinantEval k (highTestPoint k) (highTestPoint_relation k)

@[simp] theorem highTestEval_cX (i : Fin 5) : highTestEval k (cX k i) = highTestPoint k i :=
  determinantEval_cX k _ _ i

@[simp] theorem highTestEval_vHigh : highTestEval k (vHigh k) = 1 := by
  simp [vHigh, highTestPoint]

@[simp] theorem highTestEval_au_sub_d :
    highTestEval k (cX k 0 * cX k 4 - cX k 1) = 1 := by
  simp [highTestPoint]

@[simp] theorem highTestEval_au_add_d :
    highTestEval k (cX k 0 * cX k 4 + cX k 1) = 1 := by
  simp [highTestPoint]

/-- The finite list of displayed generators really generates the actual quotient algebra. -/
theorem adjoin_range_cX : Algebra.adjoin k (Set.range (cX k)) = ⊤ := by
  have heval : MvPolynomial.aeval (cX k) = Ideal.Quotient.mkₐ k (idealC k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [cX]
  rw [Algebra.adjoin_range_eq_range_aeval, heval]
  exact (AlgHom.range_eq_top _).mpr Ideal.Quotient.mk_surjective

variable [Nontrivial k]

/-- Both difference-of-squares factors are nonzero in the actual quotient. -/
theorem au_sub_d_ne_zero : cX k 0 * cX k 4 - cX k 1 ≠ 0 := by
  intro h
  have hh := congrArg (highTestEval k) h
  simp at hh

theorem au_add_d_ne_zero : cX k 0 * cX k 4 + cX k 1 ≠ 0 := by
  intro h
  have hh := congrArg (highTestEval k) h
  simp at hh

theorem cX_a_ne_zero : cX k 0 ≠ 0 := by
  intro h
  have hh := congrArg (highTestEval k) h
  simp [highTestPoint] at hh

theorem cX_u_ne_zero : cX k 4 ≠ 0 := by
  intro h
  have hh := congrArg (highTestEval k) h
  simp [highTestPoint] at hh

end StableCoordinate.Obstruction

end

end OAI
end
end

section
section
namespace OAI

/-!
# Leading components of locally nilpotent derivations

This module supplies the graded-algebra mechanism used in §5 of the
source.  Integer degrees are allowed, including negative degrees.
-/

noncomputable section

namespace StableCoordinate
namespace LeadingComponent

open DirectSum

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- Projection to one homogeneous component, regarded as an endomorphism. -/
abbrev proj (i : ℤ) : A →ₗ[k] A := GradedAlgebra.proj 𝒜 i

@[simp] theorem proj_mem (i : ℤ) (x : A) : proj 𝒜 i x ∈ 𝒜 i :=
  (DirectSum.decompose 𝒜 x i).property

theorem proj_of_mem {x : A} {i : ℤ} (hx : x ∈ 𝒜 i) : proj 𝒜 i x = x :=
  DirectSum.decompose_of_mem_same 𝒜 hx

theorem proj_of_mem_ne {x : A} {i j : ℤ} (hx : x ∈ 𝒜 i) (hij : i ≠ j) :
    proj 𝒜 j x = 0 :=
  DirectSum.decompose_of_mem_ne 𝒜 hx hij

theorem proj_mul_left {x y : A} {i j : ℤ} (hx : x ∈ 𝒜 i) :
    proj 𝒜 (i + j) (x * y) = x * proj 𝒜 j y :=
  DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hx

/-- The part of a linear map that raises homogeneous degree by exactly `m`. -/
def componentLinear (D : A →ₗ[k] A) (m : ℤ) : A →ₗ[k] A :=
  (DirectSum.toModule k ℤ A fun i =>
    (proj 𝒜 (i + m)).comp (D.comp (𝒜 i).subtype)).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem componentLinear_of_mem (D : A →ₗ[k] A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    componentLinear 𝒜 D m x = proj 𝒜 (i + m) (D x) := by
  let x' : 𝒜 i := ⟨x, hx⟩
  change componentLinear 𝒜 D m (x' : A) = _
  simp only [componentLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof,
    Submodule.subtype_apply]
  rfl

theorem componentLinear_one (D : Derivation k A A) (m : ℤ) :
    componentLinear 𝒜 D.toLinearMap m 1 = 0 := by
  rw [componentLinear_of_mem 𝒜 _ m (SetLike.GradedOne.one_mem (A := 𝒜))]
  change proj 𝒜 (0 + m) (D 1) = 0
  rw [Derivation.map_one_eq_zero, map_zero]

theorem componentLinear_mul (D : Derivation k A A) (m : ℤ) (x y : A) :
    componentLinear 𝒜 D.toLinearMap m (x * y) =
      x * componentLinear 𝒜 D.toLinearMap m y +
      y * componentLinear 𝒜 D.toLinearMap m x := by
  let E := componentLinear 𝒜 D.toLinearMap m
  change E (x * y) = x * E y + y * E x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous y =>
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      dsimp only at *
      dsimp only [E]
      rw [componentLinear_of_mem 𝒜 _ m (SetLike.GradedMul.mul_mem hx hy),
        componentLinear_of_mem 𝒜 _ m hx, componentLinear_of_mem 𝒜 _ m hy]
      change proj 𝒜 _ (D (x * y)) = _
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add]
      have h₁ : ∀ i j : ℤ, i + j + m = i + (j + m) := by omega
      have h₂ : ∀ i j : ℤ, i + j + m = j + (i + m) := by omega
      rw [h₁, proj_mul_left 𝒜 hx]
      congr 1
      rw [← h₁, h₂, proj_mul_left 𝒜 hy]
      rfl
    | add y z hy hz => simp only [mul_add, map_add, hy, hz] <;> ring
  | add x z hx hz => simp only [add_mul, map_add, hx, hz] <;> ring

/-- Every homogeneous degree-shift component of a derivation is itself a derivation. -/
def component (D : Derivation k A A) (m : ℤ) : Derivation k A A where
  toLinearMap := componentLinear 𝒜 D.toLinearMap m
  map_one_eq_zero' := componentLinear_one 𝒜 D m
  leibniz' x y := by
    simpa only [smul_eq_mul] using componentLinear_mul 𝒜 D m x y

@[simp] theorem component_apply (D : Derivation k A A) (m : ℤ) (x : A) :
    component 𝒜 D m x = componentLinear 𝒜 D.toLinearMap m x := rfl

theorem component_of_mem (D : Derivation k A A) (m : ℤ)
    {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    component 𝒜 D m x = proj 𝒜 (i + m) (D x) :=
  componentLinear_of_mem 𝒜 D.toLinearMap m hx

/-- Every homogeneous component above degree `d` vanishes. -/
def DegreeLE (d : ℤ) (x : A) : Prop :=
  ∀ j : ℤ, d < j → proj 𝒜 j x = 0

theorem degreeLE_of_mem {i : ℤ} {x : A} (hx : x ∈ 𝒜 i) :
    DegreeLE 𝒜 i x := by
  intro j hj
  exact proj_of_mem_ne 𝒜 hx (ne_of_lt hj)

theorem le_of_proj_ne_zero_of_degreeLE {d : ℤ} {x : A}
    (hx : DegreeLE 𝒜 d x) {i : ℤ}
    (hi : proj 𝒜 i x ≠ 0) : i ≤ d := by
  by_contra h
  exact hi (hx i (lt_of_not_ge h))

/-- A map's degree shift is bounded above by `m`.  This does not require
lower bounds and therefore applies to the source's integer gradings. -/
def HasShiftLE (D : A →ₗ[k] A) (m : ℤ) : Prop :=
  ∀ (i : ℤ) (x : A), x ∈ 𝒜 i → DegreeLE 𝒜 (i + m) (D x)

theorem degreeLE_map (D : A →ₗ[k] A) {m d : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : DegreeLE 𝒜 d x) :
    DegreeLE 𝒜 (d + m) (D x) := by
  classical
  intro j hj
  have hsum : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 i x = x :=
    DirectSum.sum_support_decompose 𝒜 x
  rw [← hsum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hid := le_of_proj_ne_zero_of_degreeLE 𝒜 hx ((GradedAlgebra.mem_support_iff 𝒜 x i).mp hi)
  exact hD i (proj 𝒜 i x) (proj_mem 𝒜 i x) j (by omega)

/-- At the degree bound, only the top input component can contribute to
the top output component. -/
theorem top_projection_map (D : A →ₗ[k] A) {m d : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : DegreeLE 𝒜 d x) :
    proj 𝒜 (d + m) (D x) = componentLinear 𝒜 D m (proj 𝒜 d x) := by
  classical
  rw [componentLinear_of_mem 𝒜 D m (proj_mem 𝒜 d x)]
  have hsum : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 i x = x :=
    DirectSum.sum_support_decompose 𝒜 x
  conv_lhs => rw [← hsum, map_sum, map_sum]
  apply Finset.sum_eq_single d
  · intro i hi hid
    have hle := le_of_proj_ne_zero_of_degreeLE 𝒜 hx ((GradedAlgebra.mem_support_iff 𝒜 x i).mp hi)
    exact hD i (proj 𝒜 i x) (proj_mem 𝒜 i x) (d + m) (by omega)
  · intro hd
    have hzero : proj 𝒜 d x = 0 := by
      by_contra hne
      exact hd ((GradedAlgebra.mem_support_iff 𝒜 x d).mpr hne)
    simp only [hzero, map_zero]

theorem degreeLE_iterate (D : A →ₗ[k] A) {m i : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : x ∈ 𝒜 i) (n : ℕ) :
    DegreeLE 𝒜 (i + (n : ℤ) * m) ((D : A → A)^[n] x) := by
  induction n with
  | zero => simpa using degreeLE_of_mem 𝒜 hx
  | succ n hn =>
    rw [Function.iterate_succ_apply']
    convert degreeLE_map 𝒜 D hD hn using 1
    all_goals try with_reducible_and_instances rfl
    push_cast
    ring

/-- The highest possible homogeneous component of every iterate equals
the corresponding iterate of the leading component. -/
theorem top_projection_iterate (D : A →ₗ[k] A) {m i : ℤ}
    (hD : HasShiftLE 𝒜 D m) {x : A} (hx : x ∈ 𝒜 i) (n : ℕ) :
    proj 𝒜 (i + (n : ℤ) * m) ((D : A → A)^[n] x) =
      ((componentLinear 𝒜 D m : A → A)^[n] x) := by
  induction n with
  | zero => simpa using proj_of_mem 𝒜 hx
  | succ n hn =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hindex : i + ((n + 1 : ℕ) : ℤ) * m = (i + (n : ℤ) * m) + m := by
      push_cast
      ring
    rw [hindex, top_projection_map 𝒜 D hD (degreeLE_iterate 𝒜 D hD hx n), hn]

theorem iterate_linear_zero (D : A →ₗ[k] A) (n : ℕ) :
    (D : A → A)^[n] 0 = 0 := by
  rw [← Module.End.pow_apply]
  exact map_zero _

theorem iterate_linear_add (D : A →ₗ[k] A) (n : ℕ) (x y : A) :
    (D : A → A)^[n] (x + y) = (D : A → A)^[n] x + (D : A → A)^[n] y := by
  simp only [← Module.End.pow_apply, map_add]

theorem eventually_zero_add (D : A →ₗ[k] A) {x y : A}
    (hx : ∃ n : ℕ, (D : A → A)^[n] x = 0)
    (hy : ∃ n : ℕ, (D : A → A)^[n] y = 0) :
    ∃ n : ℕ, (D : A → A)^[n] (x + y) = 0 := by
  obtain ⟨nx, hx⟩ := hx
  obtain ⟨ny, hy⟩ := hy
  refine ⟨nx + ny, ?_⟩
  rw [iterate_linear_add]
  have hx' : (D : A → A)^[nx + ny] x = 0 := by
    rw [Nat.add_comm, Function.iterate_add_apply, hx, iterate_linear_zero]
  have hy' : (D : A → A)^[nx + ny] y = 0 := by
    rw [Function.iterate_add_apply, hy, iterate_linear_zero]
  rw [hx', hy', zero_add]

/-- Taking the highest allowed shift preserves local nilpotence.  No
sign assumption on `m`, no field hypothesis, and no characteristic
hypothesis are needed for this linear-algebra fact. -/
theorem locallyNilpotent_componentLinear (D : A →ₗ[k] A) {m : ℤ}
    (hD : HasShiftLE 𝒜 D m)
    (hln : ∀ x : A, ∃ n : ℕ, (D : A → A)^[n] x = 0) :
    ∀ x : A, ∃ n : ℕ, ((componentLinear 𝒜 D m : A → A)^[n] x) = 0 := by
  intro x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, rfl⟩
  | homogeneous x =>
    obtain ⟨n, hn⟩ := hln x
    refine ⟨n, ?_⟩
    rw [← top_projection_iterate 𝒜 D hD x.property n, hn, map_zero]
  | add x y hx hy =>
    exact eventually_zero_add (componentLinear 𝒜 D m) hx hy

/-- The leading homogeneous component of a locally nilpotent derivation
is locally nilpotent, provided no component has larger degree shift. -/
theorem locallyNilpotent_component (D : Derivation k A A) {m : ℤ}
    (hD : HasShiftLE 𝒜 D.toLinearMap m)
    (hln : ∀ x : A, ∃ n : ℕ, (D : A → A)^[n] x = 0) :
    ∀ x : A, ∃ n : ℕ, ((component 𝒜 D m : A → A)^[n] x) = 0 :=
  locallyNilpotent_componentLinear 𝒜 D.toLinearMap hD hln

/-- If a derivation kills a sum with two distinct homogeneous degrees,
its leading component kills the higher-degree summand.  This is used with
`a³*b` of degree `-1` and `a²*u²-d²` of degree `2`. -/
theorem component_high_term_eq_zero (D : Derivation k A A) {m : ℤ}
    (hD : HasShiftLE 𝒜 D.toLinearMap m)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j)
    (hij : i < j) (hxy : D (x + y) = 0) : component 𝒜 D m y = 0 := by
  have hxzero : proj 𝒜 (j + m) (D x) = 0 :=
    hD i x hx (j + m) (by omega)
  have heq := congrArg (proj 𝒜 (j + m)) hxy
  rw [map_add, map_add, map_zero, hxzero, zero_add] at heq
  rw [component_of_mem 𝒜 D m hy]
  exact heq

theorem componentLinear_eq_sum [DecidableEq A] (D : A →ₗ[k] A) (m : ℤ) (x : A) :
    componentLinear 𝒜 D m x =
      ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 (i + m) (D (proj 𝒜 i x)) := by
  classical
  have hsum : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, proj 𝒜 i x = x :=
    DirectSum.sum_support_decompose 𝒜 x
  conv_lhs => rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact componentLinear_of_mem 𝒜 D m (proj_mem 𝒜 i x)

/-- A homogeneous component preserves any submodule that is preserved
by the original map and by all grading projections. -/
theorem componentLinear_preserves (D : A →ₗ[k] A) (m : ℤ) (S : Submodule k A)
    (hS : ∀ (i : ℤ) (x : A), x ∈ S → proj 𝒜 i x ∈ S)
    (hD : ∀ x : A, x ∈ S → D x ∈ S) {x : A} (hx : x ∈ S) :
    componentLinear 𝒜 D m x ∈ S := by
  classical
  rw [componentLinear_eq_sum]
  apply Submodule.sum_mem
  intro i _
  exact hS (i + m) _ (hD _ (hS i x hx))

/-- Commuting gradings preserve one another's homogeneous submodules. -/
theorem projection_preserves_of_commute
    (ℬ : ℤ → Submodule k A) [GradedAlgebra ℬ]
    (hcomm : ∀ (i j : ℤ) (x : A),
      proj 𝒜 i (proj ℬ j x) = proj ℬ j (proj 𝒜 i x))
    {i j : ℤ} {x : A} (hx : x ∈ ℬ j) : proj 𝒜 i x ∈ ℬ j := by
  rw [← proj_of_mem ℬ hx, hcomm]
  exact proj_mem ℬ j _

/-- Taking an auxiliary-degree component preserves a compatible second
grading whenever the original derivation preserves that grading. -/
theorem component_preserves_compatible_grading
    (ℬ : ℤ → Submodule k A) [GradedAlgebra ℬ]
    (hcomm : ∀ (i j : ℤ) (x : A),
      proj 𝒜 i (proj ℬ j x) = proj ℬ j (proj 𝒜 i x))
    (D : Derivation k A A) (m : ℤ)
    (hD : ∀ (j : ℤ) (x : A), x ∈ ℬ j → D x ∈ ℬ j)
    {j : ℤ} {x : A} (hx : x ∈ ℬ j) : component 𝒜 D m x ∈ ℬ j := by
  apply componentLinear_preserves 𝒜 D.toLinearMap m (ℬ j)
  · intro i x hx
    exact projection_preserves_of_commute 𝒜 ℬ hcomm hx
  · exact hD j
  · exact hx

end LeadingComponent
end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# A maximal degree shift detected on finitely many algebra generators

For an integer-graded algebra, the values of a derivation on finitely many
generators have only finitely many homogeneous components.  Thus a nonzero
derivation has a maximal degree shift which is attained on a generator.
These lemmas supply the finite-support step in the leading-derivation
construction of Sections 3 and 5 of the supplied manuscript.
-/

namespace StableCoordinate
namespace DerivationTopShift

open DirectSum GradedAlgebra

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- A nonzero element of an internally graded algebra has a nonzero
homogeneous projection. -/
theorem exists_proj_ne_zero {a : A} (ha : a ≠ 0) :
    ∃ j : ℤ, proj 𝒜 j a ≠ 0 := by
  classical
  by_contra! h
  apply ha
  apply (DirectSum.decompose 𝒜).injective
  ext j
  simpa using h j

/-- A nonzero derivation cannot vanish on all algebra generators. -/
theorem exists_generator_ne_zero (g : ι → A)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (D : Derivation k A A) (hD : D ≠ 0) :
    ∃ i, D (g i) ≠ 0 := by
  by_contra! h
  apply hD
  apply Derivation.ext_of_adjoin_eq_top (Set.range g) hg
  intro a ha
  obtain ⟨i, rfl⟩ := ha
  simpa using h i

variable [Fintype ι]

/-- Finitely many generator images admit a maximal degree shift, and for a
nonzero derivation the maximum is attained.  No sign restriction is imposed
on generator degrees or on the resulting shift. -/
theorem exists_maximal_generator_shift (g : ι → A) (d : ι → ℤ)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (D : Derivation k A A) (hD : D ≠ 0) :
    ∃ m : ℤ,
      (∀ i j, d i + m < j → proj 𝒜 j (D (g i)) = 0) ∧
      (∃ i, proj 𝒜 (d i + m) (D (g i)) ≠ 0) := by
  classical
  let S : Finset ℤ := Finset.univ.biUnion fun i =>
    ((DirectSum.decompose 𝒜 (D (g i))).support).image (fun j => j - d i)
  have memS (i : ι) (j : ℤ) (hj : proj 𝒜 j (D (g i)) ≠ 0) : j - d i ∈ S := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨j, (GradedAlgebra.mem_support_iff 𝒜 _ _).mpr hj, rfl⟩
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_generator_ne_zero g hg D hD
    obtain ⟨j, hj⟩ := exists_proj_ne_zero 𝒜 hi
    exact ⟨j - d i, memS i j hj⟩
  refine ⟨S.max' hS, ?_, ?_⟩
  · intro i j hj
    by_contra hne
    have hle := Finset.le_max' S (j - d i) (memS i j hne)
    omega
  · have hm : S.max' hS ∈ S := Finset.max'_mem S hS
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
    refine ⟨i, ?_⟩
    have hidx : d i + S.max' hS = j := by omega
    rw [hidx]
    exact (GradedAlgebra.mem_support_iff 𝒜 _ _).mp hj


/-- For a family of homogeneous component derivations, vanishing outside the
finite shift support can be tested solely on algebra generators. -/
theorem exists_maximal_component (g : ι → A) (d : ι → ℤ)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (D : Derivation k A A) (hD : D ≠ 0)
    (E : ℤ → Derivation k A A)
    (hE : ∀ m i, E m (g i) = proj 𝒜 (d i + m) (D (g i))) :
    ∃ m : ℤ, E m ≠ 0 ∧ ∀ n, m < n → E n = 0 := by
  obtain ⟨m, hbound, i, hi⟩ := exists_maximal_generator_shift 𝒜 g d hg D hD
  refine ⟨m, ?_, ?_⟩
  · intro hzero
    apply hi
    rw [← hE, hzero]
    rfl
  · intro n hn
    apply Derivation.ext_of_adjoin_eq_top (Set.range g) hg
    intro a ha
    obtain ⟨i, rfl⟩ := ha
    rw [hE]
    exact hbound i (d i + n) (by omega)

/-- Once homogeneous components are constructed, finite algebra generation
provides a single upper degree-shift bound on every homogeneous input, with
an attained nonzero top derivation.  This is the hypothesis needed for the
leading-component local-nilpotence argument. -/
theorem exists_top_component_and_global_bound
    (g : ι → A) (d : ι → ℤ)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (hhom : ∀ i, g i ∈ 𝒜 (d i))
    (D : Derivation k A A) (hD : D ≠ 0)
    (E : ℤ → Derivation k A A)
    (hE : ∀ m i (x : A), x ∈ 𝒜 i →
      E m x = proj 𝒜 (i + m) (D x)) :
    ∃ m : ℤ, E m ≠ 0 ∧
      (∀ n, m < n → E n = 0) ∧
      (∀ i (x : A), x ∈ 𝒜 i → ∀ j, i + m < j → proj 𝒜 j (D x) = 0) := by
  obtain ⟨m, hm, hmax⟩ := exists_maximal_component 𝒜 g d hg D hD E
    (fun m i => hE m (d i) (g i) (hhom i))
  refine ⟨m, hm, hmax, ?_⟩
  intro i x hx j hj
  have heq := hE (j - i) i x hx
  have hz := hmax (j - i) (by omega)
  rw [hz] at heq
  have hidx : i + (j - i) = j := by omega
  rw [hidx] at heq
  exact heq.symm

end DerivationTopShift
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# A nonzero leading locally nilpotent derivation

This module combines finite algebra generation with the actual homogeneous
component construction.  It establishes the auxiliary-grading passage in
§5 of the source without assuming a global degree-shift bound.
-/

noncomputable section

namespace StableCoordinate
namespace LeadingComponent

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [Fintype ι]
variable (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- Every nonzero locally nilpotent derivation of a finitely generated
integer-graded algebra with homogeneous generators has a nonzero leading
homogeneous locally nilpotent component. -/
theorem exists_nonzero_locallyNilpotent_component
    (g : ι → A) (d : ι → ℤ)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (hhom : ∀ i, g i ∈ 𝒜 (d i))
    (D : Derivation k A A) (hD : D ≠ 0)
    (hln : ∀ x : A, ∃ n : ℕ, (D : A → A)^[n] x = 0) :
    ∃ m : ℤ, component 𝒜 D m ≠ 0 ∧
      HasShiftLE 𝒜 D.toLinearMap m ∧
      (∀ x : A, ∃ n : ℕ, ((component 𝒜 D m : A → A)^[n] x) = 0) := by
  obtain ⟨m, hm, _, hbound⟩ :=
    DerivationTopShift.exists_top_component_and_global_bound 𝒜 g d hg hhom D hD
      (component 𝒜 D) (fun m _ _ hx => component_of_mem 𝒜 D m hx)
  exact ⟨m, hm, hbound, locallyNilpotent_component 𝒜 D hbound hln⟩

/-- The source's auxiliary-grading reduction: if a locally nilpotent
derivation annihilates a sum of two distinct homogeneous degrees, its
nonzero leading locally nilpotent component annihilates the higher part. -/
theorem exists_nonzero_locallyNilpotent_component_annihilating_top
    (g : ι → A) (d : ι → ℤ)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (hhom : ∀ i, g i ∈ 𝒜 (d i))
    (D : Derivation k A A) (hD : D ≠ 0)
    (hln : ∀ x : A, ∃ n : ℕ, (D : A → A)^[n] x = 0)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j)
    (hij : i < j) (hxy : D (x + y) = 0) :
    ∃ m : ℤ, component 𝒜 D m ≠ 0 ∧
      (∀ z : A, ∃ n : ℕ, ((component 𝒜 D m : A → A)^[n] z) = 0) ∧
      component 𝒜 D m y = 0 := by
  obtain ⟨m, hm, hbound, hnil⟩ :=
    exists_nonzero_locallyNilpotent_component 𝒜 g d hg hhom D hD hln
  exact ⟨m, hm, hnil, component_high_term_eq_zero 𝒜 D hbound hx hy hij hxy⟩

/-- The leading component also preserves a compatible second grading.
This packages the full leading-component step of the source's rigidity
proof, including preservation of the fiber weights. -/
theorem exists_nonzero_locallyNilpotent_component_compatible
    (ℬ : ℤ → Submodule k A) [GradedAlgebra ℬ]
    (hcomm : ∀ (i j : ℤ) (x : A),
      proj 𝒜 i (proj ℬ j x) = proj ℬ j (proj 𝒜 i x))
    (g : ι → A) (d : ι → ℤ)
    (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (hhom : ∀ i, g i ∈ 𝒜 (d i))
    (D : Derivation k A A) (hD : D ≠ 0)
    (hln : ∀ x : A, ∃ n : ℕ, (D : A → A)^[n] x = 0)
    (hpres : ∀ (r : ℤ) (z : A), z ∈ ℬ r → D z ∈ ℬ r)
    {i j : ℤ} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j)
    (hij : i < j) (hxy : D (x + y) = 0) :
    ∃ m : ℤ, component 𝒜 D m ≠ 0 ∧
      (∀ z : A, ∃ n : ℕ, ((component 𝒜 D m : A → A)^[n] z) = 0) ∧
      (∀ (r : ℤ) (z : A), z ∈ ℬ r → component 𝒜 D m z ∈ ℬ r) ∧
      component 𝒜 D m y = 0 := by
  obtain ⟨m, hm, hnil, htop⟩ :=
    exists_nonzero_locallyNilpotent_component_annihilating_top 𝒜 g d hg hhom D hD hln
      hx hy hij hxy
  refine ⟨m, hm, hnil, ?_, htop⟩
  intro r z hz
  exact component_preserves_compatible_grading 𝒜 ℬ hcomm D m hpres hz

end LeadingComponent
end StableCoordinate

end

end OAI
end
end

section
section
namespace OAI

/-!
# Leading locally nilpotent reduction on the actual determinant ring

This is the auxiliary-grading step in the source's rigidity argument.  The
input is a nonzero locally nilpotent derivation on the concrete determinant
quotient preserving fiber weights and killing the exact obstruction `v`.
The output is a nonzero locally nilpotent derivation with the same fiber
weight property fixing `a`, `d`, and `u`.  All finite generation, grading,
domain, characteristic, and nonvanishing premises are discharged for this
quotient; none is added to the conclusion as an unproved interface.
-/

noncomputable section

namespace StableCoordinate.Obstruction

variable (k : Type*) [Field k] [CharZero k]

/-- The actual leading-component reduction in the determinant quotient.

Auxiliary degrees `-1` and `2` of the two parts of `v` are kept separate,
and compatibility with the second grading retains the fiber weights.
Factorial closure then splits the nonzero difference-of-squares factors.
-/
theorem exists_nonzero_lnd_fixing_a_d_u
    (D : Derivation k (C k) (C k))
    (hD : D ≠ 0) (hln : IsLocallyNilpotent D)
    (hpres : ∀ (n : ℤ) (x : C k), x ∈ fiberPiece k n → D x ∈ fiberPiece k n)
    (hv : D (v k) = 0) :
    ∃ E : Derivation k (C k) (C k), E ≠ 0 ∧ IsLocallyNilpotent E ∧
      (∀ (n : ℤ) (x : C k), x ∈ fiberPiece k n → E x ∈ fiberPiece k n) ∧
      E (cX k 0) = 0 ∧ E (cX k 1) = 0 ∧ E (cX k 4) = 0 := by
  let : IsDomain (C k) := by
    change IsDomain (DeterminantDomain.DeterminantRing k)
    infer_instance
  let : CharZero (C k) := Algebra.charZero_of_charZero k (C k)
  have hv' : D (vLow k + vHigh k) = 0 := by
    rw [← v_eq_low_add_high]
    exact hv
  obtain ⟨m, hm, hnil, hcompatible, htop⟩ :=
    LeadingComponent.exists_nonzero_locallyNilpotent_component_compatible
      (auxiliaryPiece k) (fiberPiece k) (auxiliary_fiber_proj_commute k)
      (cX k) auxiliaryWeight (adjoin_range_cX k) (cX_mem_auxiliaryPiece k)
      D hD hln hpres (vLow_mem_auxiliaryPiece k) (vHigh_mem_auxiliaryPiece k)
      (by decide : (-1 : ℤ) < 2) hv'
  let E := LeadingComponent.component (auxiliaryPiece k) D m
  have hfixed : E (cX k 0) = 0 ∧ E (cX k 1) = 0 ∧ E (cX k 4) = 0 :=
    lnd_fixed_of_difference_of_squares E hnil
      (cX_a_ne_zero k) (cX_u_ne_zero k)
      (au_sub_d_ne_zero k) (au_add_d_ne_zero k) htop
  exact ⟨E, hm, hnil, hcompatible, hfixed⟩

end StableCoordinate.Obstruction

end

end OAI
end
end

section
section
namespace OAI

/-!
# Coefficients of derivations on the determinant-one hypersurface

This file formalizes the coefficient step of §5, equation `rig:q`, from the
supplied manuscript.  No local nilpotence or domain hypothesis is needed for
this purely algebraic step.  The nonzero criterion uses the stated generation
hypothesis rather than silently assuming the five displayed elements generate.
-/

namespace StableCoordinate

section DeterminantIdentities

variable {A : Type*} [CommRing A]

/-- The first coefficient identity follows from the determinant-one relation. -/
theorem determinant_coefficient_left (a d b c B C : A)
    (hdet : a * c - b * d = 1) (hcompat : a * C = d * B) :
    B = a * (c * B - b * C) := by
  symm
  calc
    a * (c * B - b * C) = (a * c - b * d) * B + b * (d * B - a * C) := by ring
    _ = B := by rw [hdet, hcompat]; ring

/-- The second coefficient identity follows from the same relation. -/
theorem determinant_coefficient_right (a d b c B C : A)
    (hdet : a * c - b * d = 1) (hcompat : a * C = d * B) :
    C = d * (c * B - b * C) := by
  symm
  calc
    d * (c * B - b * C) = (a * c - b * d) * C + c * (d * B - a * C) := by ring
    _ = C := by rw [hdet, hcompat]; ring

end DeterminantIdentities

section Derivations

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Differentiating `ac - bd = 1`, when `a,d` are invariant. -/
theorem derivation_determinant_compatibility (D : Derivation k A A)
    (a d b c : A) (hdet : a * c - b * d = 1)
    (ha : D a = 0) (hd : D d = 0) :
    a * D c = d * D b := by
  have h := congrArg D hdet
  simpa only [map_sub, Derivation.leibniz, ha, hd, smul_eq_mul,
    mul_zero, add_zero, zero_add, Derivation.map_one_eq_zero, sub_eq_zero] using h

/-- The source coefficient `q = c D(b) - b D(c)`. -/
def rigidityCoefficient (D : Derivation k A A) (b c : A) : A :=
  c * D b - b * D c

/-- The two identities in source equation `rig:q` in arbitrary commutative algebras. -/
theorem derivation_rigidityCoefficient (D : Derivation k A A)
    (a d b c : A) (hdet : a * c - b * d = 1)
    (ha : D a = 0) (hd : D d = 0) :
    D b = a * rigidityCoefficient D b c ∧ D c = d * rigidityCoefficient D b c := by
  have hcompat := derivation_determinant_compatibility D a d b c hdet ha hd
  exact ⟨determinant_coefficient_left a d b c (D b) (D c) hdet hcompat,
    determinant_coefficient_right a d b c (D b) (D c) hdet hcompat⟩

end Derivations

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Rigidity helpers on the actual determinant quotient

These results instantiate the general derivation arguments on the exact ring
`k[a,d,b,c,u]/(ac-bd-1)`.  Generator nonvanishing is proved by an algebraic
point, not assumed or inferred from an unproved localization identification.
-/

noncomputable section

namespace StableCoordinate.DeterminantRing

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- A point at which the factors used by the rigidity argument are nonzero. -/
def factorPoint : C k →ₐ[k] k := lift 1 0 0 1 1 (by simp)

@[simp] theorem factorPoint_a : factorPoint k (a k) = 1 := by simp [factorPoint]
@[simp] theorem factorPoint_d : factorPoint k (d k) = 0 := by simp [factorPoint]
@[simp] theorem factorPoint_u : factorPoint k (u k) = 1 := by simp [factorPoint]

/-- The scalar inclusion is injective, witnessed by `factorPoint`. -/
theorem algebraMap_injective : Function.Injective (algebraMap k (C k)) := by
  intro x y h
  have h' := congrArg (factorPoint k) h
  simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h'

instance instCharZero [CharZero k] : CharZero (C k) :=
  charZero_of_injective_algebraMap (algebraMap_injective k)

instance instNontrivial [Nontrivial k] : Nontrivial (C k) :=
  Function.Injective.nontrivial (algebraMap_injective k)

/-- Every element of the determinant ring has a polynomial representative. -/
theorem mk_surjective : Function.Surjective (mk k) :=
  Ideal.Quotient.mk_surjective

/-- A derivation is determined by its five generator values. -/
theorem derivation_eq_zero (D : Derivation k (C k) (C k))
    (ha : D (a k) = 0) (hd : D (d k) = 0) (hb : D (b k) = 0)
    (hc : D (c k) = 0) (hu : D (u k) = 0) : D = 0 := by
  apply DFunLike.ext
  intro z
  obtain ⟨p, rfl⟩ := mk_surjective k z
  change D (mk k p) = 0
  induction p using MvPolynomial.induction_on with
  | C r =>
      change D (algebraMap k (C k) r) = 0
      exact D.map_algebraMap r
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p i hp =>
      rw [map_mul, D.leibniz, hp, smul_zero, add_zero]
      have hi : D (mk k (X i)) = 0 := by
        fin_cases i
        · exact ha
        · exact hd
        · exact hb
        · exact hc
        · exact hu
      rw [hi, smul_zero]

end StableCoordinate.DeterminantRing

end

end OAI
end
end

section
section
namespace OAI

/-!
# The final elementary step of determinant rigidity

A derivation which fixes the three polynomial base generators is determined
by a single coefficient.  Preservation of the actual fiber grading makes that
coefficient have weight `-2`.  If it lies in the polynomial base, whose weights
are nonnegative, it vanishes; so does the derivation.  The coefficient's
polynomiality is supplied separately by the locally nilpotent chart argument.
-/

namespace StableCoordinate.DeterminantRing

variable (k : Type*) [CommRing k]

/-- The actual weight obstruction annihilates every vertical derivation whose
coefficient is polynomial in the base variables. -/
theorem derivation_eq_zero_of_fixed_base_and_coefficient_mem
    (D : Derivation k (C k) (C k))
    (ha : D (a k) = 0) (hd : D (d k) = 0) (hu : D (u k) = 0)
    (hgraded : ∀ n : ℤ, ∀ x ∈ Obstruction.fiberPiece k n,
      D x ∈ Obstruction.fiberPiece k n)
    (hq : rigidityCoefficient D (b k) (c k) ∈ (baseMap (k := k)).range) :
    D = 0 := by
  have hb : b k ∈ Obstruction.fiberPiece k (-1) := by
    change Obstruction.cX k 2 ∈ Obstruction.fiberPiece k (-1)
    simpa [Obstruction.fiberWeight] using Obstruction.cX_mem_fiberPiece k 2
  have hc : c k ∈ Obstruction.fiberPiece k (-1) := by
    change Obstruction.cX k 3 ∈ Obstruction.fiberPiece k (-1)
    simpa [Obstruction.fiberWeight] using Obstruction.cX_mem_fiberPiece k 3
  have hzero : rigidityCoefficient D (b k) (c k) = 0 :=
    DeterminantGradedObstruction.coefficient_eq_zero_of_mem_baseRange k
      (hgraded (-1) (b k) hb) (hgraded (-1) (c k) hc) hq
  obtain ⟨hb', hc'⟩ := derivation_rigidityCoefficient D (a k) (d k) (b k) (c k)
    (determinant_relation k) ha hd
  rw [hzero, mul_zero] at hb' hc'
  exact derivation_eq_zero k D ha hd hb' hc' hu

end StableCoordinate.DeterminantRing

end OAI
end
end

section
section
namespace OAI

/-!
# Enlarging the coefficient ring of a derivation

For the two polynomial charts in Section 5, a derivation annihilating the
coefficient ring can be regarded as linear over that ring.  The second lemma
shows that annihilation of the original coefficient algebra implies
annihilation of its localization, so this upgrade introduces no new condition.
-/

namespace StableCoordinate
namespace DerivationScalarUpgrade

variable {k A S : Type*} [CommRing k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra S A]

/-- View a derivation as linear over any coefficient algebra that it kills. -/
def upgrade (D : Derivation k A A) (hS : ∀ s : S, D (algebraMap S A s) = 0) :
    Derivation S A A where
  toFun := D
  map_add' := D.map_add
  map_smul' s a := by
    simp [Algebra.smul_def, hS]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

@[simp] theorem upgrade_apply (D : Derivation k A A)
    (hS : ∀ s : S, D (algebraMap S A s) = 0) (a : A) :
    upgrade D hS a = D a := rfl

/-- Local nilpotence survives the coefficient-ring upgrade. -/
theorem upgrade_locallyNilpotent (D : Derivation k A A)
    (hS : ∀ s : S, D (algebraMap S A s) = 0)
    (hD : ∀ a : A, ∃ n : ℕ, (D : A → A)^[n] a = 0) :
    ∀ a : A, ∃ n : ℕ, (upgrade D hS : A → A)^[n] a = 0 := hD

/-- It suffices to check invariance of the images of polynomial generators. -/
theorem annihilates_mvPolynomial {σ : Type*} (D : Derivation k A A)
    (φ : MvPolynomial σ k →ₐ[k] A)
    (hX : ∀ j : σ, D (φ (MvPolynomial.X j)) = 0) :
    ∀ p : MvPolynomial σ k, D (φ p) = 0 := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap k (MvPolynomial σ k) r from rfl,
      AlgHom.commutes, D.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, hX, hp, smul_zero, add_zero]

section Localization

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
variable (M : Submonoid R) [IsLocalization M L]

include M

/-- If a derivation kills the image of the original coefficient algebra,
it also kills the image of its entire localization. -/
theorem annihilates_localization (D : Derivation k A A) (φ : L →+* A)
    (hR : ∀ r : R, D (φ (algebraMap R L r)) = 0) :
    ∀ l : L, D (φ l) = 0 := by
  intro l
  obtain ⟨⟨r, m⟩, hm⟩ := IsLocalization.surj M l
  have hd := congrArg D (congrArg φ hm)
  simp only [map_mul, Derivation.leibniz, hR, smul_eq_mul,
    mul_zero, zero_add] at hd
  exact ((IsLocalization.map_units L m).map φ).mul_right_eq_zero.mp hd

end Localization

end DerivationScalarUpgrade
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Locally nilpotent derivations in one polynomial variable

This file supplies the one-variable derivation step in the proof of
Proposition `prop:rigidity`, §5 of the source manuscript. Over an integral domain of
characteristic zero, a locally nilpotent derivation of `K[X]` maps `X` to
a constant. Local nilpotence is stated explicitly as the vanishing of a
sufficiently high iterate on every polynomial.
-/

namespace StableCoordinate
namespace UnivariateLND

open Polynomial

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]

omit [IsDomain K] [CharZero K] in
/-- A derivation of a univariate polynomial algebra is multiplication of
the ordinary derivative by its value on the indeterminate. -/
theorem apply_eq_derivative_mul (D : Derivation K K[X] K[X]) (p : K[X]) :
    D p = p.derivative * D X := by
  simpa using D.map_aeval p (X : K[X])

/-- If the value on `X` has positive degree, a derivation preserves
positive degree. This excludes nilpotence on `X`. -/
theorem natDegree_apply_pos (D : Derivation K K[X] K[X])
    (hD : 0 < (D X).natDegree) {p : K[X]} (hp : 0 < p.natDegree) :
    0 < (D p).natDegree := by
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr (Nat.ne_of_gt hp)
  have hD' : D X ≠ 0 := by
    intro h
    simp [h] at hD
  rw [apply_eq_derivative_mul, natDegree_mul hp' hD', natDegree_derivative]
  omega

/-- Every iterate on `X` retains positive degree if the value on `X`
has positive degree. -/
theorem natDegree_iterate_X_pos (D : Derivation K K[X] K[X])
    (hD : 0 < (D X).natDegree) (n : ℕ) :
    0 < (((D : K[X] → K[X])^[n]) X).natDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact natDegree_apply_pos D hD ih

/-- Vanishing of one iterate on the indeterminate already forces a
univariate derivation's value on the indeterminate to have degree zero. -/
theorem natDegree_apply_X_eq_zero_of_iterate_eq_zero
    (D : Derivation K K[X] K[X])
    (hD : ∃ n : ℕ, ((D : K[X] → K[X])^[n]) X = 0) :
    (D X).natDegree = 0 := by
  by_contra h
  obtain ⟨n, hn⟩ := hD
  have hp := natDegree_iterate_X_pos D (Nat.pos_of_ne_zero h) n
  simp [hn] at hp

/-- The needed rigidity fact: every locally nilpotent derivation of a
one-variable polynomial algebra over a characteristic-zero domain sends
the variable to a constant in the coefficient field. -/
theorem apply_X_eq_C_of_locallyNilpotent (D : Derivation K K[X] K[X])
    (hD : ∀ p : K[X], ∃ n : ℕ, ((D : K[X] → K[X])^[n]) p = 0) :
    D X = C ((D X).coeff 0) := by
  exact eq_C_of_natDegree_eq_zero
    (natDegree_apply_X_eq_zero_of_iterate_eq_zero D (hD X))

end UnivariateLND
end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# Constant coefficients forced by a locally nilpotent derivation on a chart

This is the complete one-chart part of the §5 rigidity argument.  Starting
with a locally nilpotent derivation of `A`, not with an assumed derivation on
the chart, we localize at an invariant element, transport through a polynomial
chart, and enlarge the coefficient ring to its localization.  The one-variable
LND theorem then forces a vertical coefficient to be constant on the chart.
-/

noncomputable section

namespace StableCoordinate.ChartLNDConstant

open Polynomial LocalizationLND

variable {k R A L S : Type*}
  [CommRing k] [CommRing R] [CommRing A] [CommRing L] [CommRing S]
  [Algebra k R] [Algebra k A] [Algebra k L] [Algebra k S]
  [Algebra A L] [IsScalarTower k A L]
  [Algebra R S]
  [IsDomain S] [CharZero S]
  (i : R →ₐ[k] A) (a : R)
  [IsLocalization.Away (i a) L] [IsLocalization.Away a S]

/-- A chart coordinate coefficient is constant if it occurs in the derivative
of the polynomial chart variable, multiplied by the inverted coefficient.
All localization, transport, scalar-linearity, and nilpotence obligations are
proved from the original derivation and the displayed chart identities. -/
theorem chart_coefficient_eq_C
    (D : Derivation k A A)
    (hD : ∀ x : A, ∃ n : ℕ, ((D : A → A)^[n]) x = 0)
    (hi : ∀ r : R, D (i r) = 0)
    (e : L ≃ₐ[k] S[X])
    (he : ∀ r : R, e (algebraMap A L (i r)) = C (algebraMap R S r))
    (b q : A)
    (hb : e (algebraMap A L b) = X)
    (hDb : D b = i a * q) :
    e (algebraMap A L q) = C ((e (algebraMap A L q)).coeff 0) := by
  have hden : ∀ m : Submonoid.powers (i a), D (m : A) = 0 := by
    rintro ⟨m, hm⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff m (i a)).mp hm
    simp only [Derivation.leibniz_pow, hi a, smul_zero]
  let DL : Derivation k L L :=
    localizeTo D (Submonoid.powers (i a)) hden L
  let E : Derivation k S[X] S[X] := transport DL e
  have hEmap (x : A) :
      E (e (algebraMap A L x)) = e (algebraMap A L (D x)) := by
    dsimp only [E, DL]
    rw [transport_apply, localizeTo_algebraMap]
  have hELND : ∀ p : S[X], ∃ n : ℕ, ((E : S[X] → S[X])^[n]) p = 0 :=
    transport_locallyNilpotent DL e
      (localizeTo_locallyNilpotent D (Submonoid.powers (i a)) hden L hD)
  have hEC : ∀ s : S, E (C s) = 0 := by
    apply DerivationScalarUpgrade.annihilates_localization
      (Submonoid.powers a) E (C : S →+* S[X])
    intro r
    rw [← he r, hEmap, hi, map_zero, map_zero]
  let ES : Derivation S S[X] S[X] := DerivationScalarUpgrade.upgrade E hEC
  have hESLND : ∀ p : S[X], ∃ n : ℕ, ((ES : S[X] → S[X])^[n]) p = 0 :=
    DerivationScalarUpgrade.upgrade_locallyNilpotent E hEC hELND
  have hESX : ES X = C (algebraMap R S a) * e (algebraMap A L q) := by
    change E X = _
    rw [← hb, hEmap, hDb, map_mul, map_mul, he]
  have hconst := UnivariateLND.apply_X_eq_C_of_locallyNilpotent ES hESLND
  rw [hESX, coeff_C_mul, C_mul] at hconst
  exact ((IsLocalization.Away.algebraMap_isUnit (S := S) a).map
    (C : S →+* S[X])).mul_left_cancel hconst

end StableCoordinate.ChartLNDConstant

end

end OAI
end
end

section
section
namespace OAI

/-!
# The two-localization intersection used in the rigidity argument

This module supplies the denominator-clearing step in Section 5 of the source:
for relatively prime elements `a` and `d` in a unique factorization domain,
the localizations away from `a` and `d` intersect in the original ring inside
its fraction field.  Relative primeness here means that every common divisor
is a unit; it does *not* incorrectly assume that the ideal `(a,d)` is the unit
ideal.
-/

namespace StableCoordinate

section DenominatorClearing

variable {A K : Type*} [CommRing A] [IsDomain A] [DecompositionMonoid A]
  [CommRing K] [IsDomain K] [Algebra A K]

/-- Clearing two relatively prime power denominators forces an element of an
overring into the original ring.  The overring need not be a field. -/
theorem exists_algebraMap_eq_of_two_power_denominators
    (hinj : Function.Injective (algebraMap A K))
    {a d : A} (ha : a ≠ 0) (had : IsRelPrime a d)
    {z : K} {m n : ℕ} {r s : A}
    (hr : z * algebraMap A K (a ^ m) = algebraMap A K r)
    (hs : z * algebraMap A K (d ^ n) = algebraMap A K s) :
    ∃ t : A, algebraMap A K t = z := by
  have hcross : r * d ^ n = s * a ^ m := by
    apply hinj
    simp only [map_mul]
    rw [← hr, ← hs]
    exact mul_right_comm _ _ _
  have hdiv : a ^ m ∣ r :=
    had.pow.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_left (a ^ m) s)
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨t, ?_⟩
  apply mul_right_cancel₀ (show algebraMap A K (a ^ m) ≠ 0 from
    fun h ↦ pow_ne_zero m ha (hinj (h.trans (map_zero _).symm)))
  rw [hr, ht, map_mul, mul_comm]

end DenominatorClearing

section FractionField

variable {A : Type*} [CommRing A] [IsDomain A]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

variable [DecompositionMonoid A]

end FractionField

section PolynomialVariables

variable {k σ : Type*} [Field k]

/-- Distinct independent polynomial variables are relatively prime in the
common-divisor sense required by the intersection argument. -/
theorem isRelPrime_X_of_ne {i j : σ} (hij : i ≠ j) :
    IsRelPrime (MvPolynomial.X i : MvPolynomial σ k) (MvPolynomial.X j) := by
  apply MvPolynomial.X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
  simpa only [MvPolynomial.X_dvd_X] using hij

end PolynomialVariables

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# The coefficient-ring step in the two-chart rigidity argument

A polynomial chart over a principal localization detects coefficients which
belong to the fraction field of the coefficient ring.  This module proves the
step by denominator clearing.  In particular, it does not require choosing a
common overfield or treating a set-theoretic chart as an algebraic chart.

The intended application is `R = k[a,d,u]` and
`A = k[a,d,b,c,u]/(ac-bd-1)`.  The two actual injective algebra maps to
`R[a⁻¹][b]` and `R[d⁻¹][c]` are supplied by the determinant-ring charts.
-/

namespace StableCoordinate.ChartIntersection

open Polynomial

section Chart

variable {R A S : Type*} [CommRing R] [IsDomain R]
  [CommRing A] [Algebra R A]
  [CommRing S] [IsDomain S] [Algebra R S]
  {a : R} [IsLocalization.Away a S]

omit [IsDomain S] in
/-- The canonical map to a localization away from a nonzero element is injective. -/
theorem away_algebraMap_injective (ha : a ≠ 0) :
    Function.Injective (algebraMap R S) := by
  apply IsLocalization.injective (M := Submonoid.powers a) S
  rintro x ⟨m, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m ha)

omit [IsDomain R] [IsDomain S] in
/-- An injective polynomial chart whose value is constant supplies a power
of the localized element as a denominator in the original algebra. -/
theorem has_power_denominator_of_chart_constant
    (e : A →ₐ[R] Polynomial S) (he : Function.Injective e)
    {q : A} {v : S} (hconst : e q = C v) :
    ∃ (m : ℕ) (t : R), q * algebraMap R A (a ^ m) = algebraMap R A t := by
  obtain ⟨m, t, ht⟩ := IsLocalization.Away.surj a v
  refine ⟨m, t, he ?_⟩
  simp only [map_mul, AlgHom.commutes, Polynomial.algebraMap_apply]
  rw [hconst, ← map_mul, map_pow]
  exact congrArg C ht

end Chart

section Intersection

variable {R A S T : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  [CommRing A] [IsDomain A] [Algebra R A]
  [CommRing S] [IsDomain S] [Algebra R S]
  [CommRing T] [IsDomain T] [Algebra R T]
  {a d : R} [IsLocalization.Away a S] [IsLocalization.Away d T]

omit [IsDomain S] [IsDomain T] in
/-- A constant in both polynomial charts lies in the base ring.  This
version is suited to locally nilpotent derivations of the two chart rings,
which directly show that both chart images of the rigidity coefficient are
constant; no common fraction field needs to be constructed. -/
theorem mem_range_of_two_constant_charts
    (ha : a ≠ 0) (had : IsRelPrime a d)
    (e : A →ₐ[R] Polynomial S) (he : Function.Injective e)
    (f : A →ₐ[R] Polynomial T) (hf : Function.Injective f)
    {q : A} {v : S} {w : T} (hq : e q = C v) (hq' : f q = C w) :
    q ∈ Set.range (algebraMap R A) := by
  obtain ⟨m, u, hu⟩ := has_power_denominator_of_chart_constant (a := a) e he hq
  obtain ⟨n, v, hv⟩ := has_power_denominator_of_chart_constant (a := d) f hf hq'
  have hbase : Function.Injective (algebraMap R A) := by
    intro x y hxy
    apply away_algebraMap_injective (S := S) ha
    apply Polynomial.C_injective
    simpa only [AlgHom.commutes, Polynomial.algebraMap_apply] using congrArg e hxy
  exact exists_algebraMap_eq_of_two_power_denominators hbase ha had hu hv

end Intersection

section RingCharts

variable {R A S T : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  [CommRing A] [IsDomain A]
  [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  {a d : R} [IsLocalization.Away a S] [IsLocalization.Away d T]

/-- Ring-homomorphism interface for actual quotient charts.  The commuting
squares are explicit, so callers do not have to install an algebra structure
on the hypersurface over its polynomial coefficient subring. -/
theorem exists_base_of_two_ring_charts
    (ι : R →+* A) (ha : a ≠ 0) (had : IsRelPrime a d)
    (e : A →+* Polynomial S) (he : Function.Injective e)
    (f : A →+* Polynomial T) (hf : Function.Injective f)
    (heBase : ∀ r, e (ι r) = Polynomial.C (algebraMap R S r))
    (hfBase : ∀ r, f (ι r) = Polynomial.C (algebraMap R T r))
    {q : A} {v : S} {w : T}
    (hq : e q = Polynomial.C v) (hq' : f q = Polynomial.C w) :
    ∃ t : R, ι t = q := by
  let : Algebra R A := ι.toAlgebra
  let e' : A →ₐ[R] Polynomial S :=
    { e with commutes' := heBase }
  let f' : A →ₐ[R] Polynomial T :=
    { f with commutes' := hfBase }
  exact mem_range_of_two_constant_charts ha had e' he f' hf hq hq'

end RingCharts

end StableCoordinate.ChartIntersection

end OAI
end
end

section
section
namespace OAI

/-!
# The actual coefficient-ring intersection for the determinant hypersurface

This is the two-chart coefficient-membership step in source Section 5, now
instantiated on the exact quotient `k[a,d,b,c,u]/(ac-bd-1)`.  The chart maps,
their injectivity, the domain property, and independence of `a,d,u` are all
proved constructions.  No chart or domain assumption remains in the theorems.
-/

namespace StableCoordinate.DeterminantRing

open MvPolynomial

variable (k : Type*) [Field k]

/-- If an element of the determinant ring is a coefficient in each of its two
polynomial charts, it belongs to the actual polynomial subring `k[a,d,u]`. -/
theorem exists_base_of_constant_charts {q : C k}
    {v : BaseAway k 0} {w : BaseAway k 1}
    (hA : chartMapA k q = Polynomial.C v)
    (hD : chartMapD k q = Polynomial.C w) :
    ∃ r : Base k, baseMap r = q := by
  exact ChartIntersection.exists_base_of_two_ring_charts
    (baseMap (k := k)).toRingHom (MvPolynomial.X_ne_zero (0 : Fin 3))
    (StableCoordinate.isRelPrime_X_of_ne (k := k) (i := (0 : Fin 3))
      (j := (1 : Fin 3)) (by decide))
    (chartMapA k).toRingHom (chartMapA_injective k)
    (chartMapD k).toRingHom (chartMapD_injective k)
    (chartMapA_baseMap k) (chartMapD_baseMap k) hA hD

end StableCoordinate.DeterminantRing

end OAI
end
end

section
section
namespace OAI

/-!
# Vertical locally nilpotent derivations of the determinant ring

The vertical-coefficient step is the assertion in Section 5 that a locally
nilpotent derivation fixing `a,d,u` has coefficient in `k[a,d,u]`.  The
coefficient is the actual element `c * D b - b * D c` of the determinant-one
quotient, not an assumed polynomial representative.
-/

noncomputable section

namespace StableCoordinate.VerticalLND

open DeterminantRing

variable {k : Type*} [CommRing k]

/-- Fixing the three displayed variables means fixing the entire polynomial
coefficient subalgebra; no algebraic-independence assumption is inserted. -/
theorem annihilates_baseMap (D : Derivation k (DeterminantRing.C k) (DeterminantRing.C k))
    (ha : D (a k) = 0) (hd : D (d k) = 0) (hu : D (u k) = 0) :
    ∀ p : Base k, D (baseMap p) = 0 := by
  apply DerivationScalarUpgrade.annihilates_mvPolynomial D baseMap
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hd
  · simpa using hu

/-- The source's common coefficient in the two remaining generator values. -/
def coefficient (D : Derivation k (DeterminantRing.C k) (DeterminantRing.C k)) :
    DeterminantRing.C k := rigidityCoefficient D (b k) (c k)

/-- The coefficient formulas hold in the exact determinant quotient. -/
theorem coefficient_equations
    (D : Derivation k (DeterminantRing.C k) (DeterminantRing.C k))
    (ha : D (a k) = 0) (hd : D (d k) = 0) :
    D (b k) = a k * coefficient D ∧ D (c k) = d k * coefficient D :=
  derivation_rigidityCoefficient D (a k) (d k) (b k) (c k)
    (determinant_relation k) ha hd



section CharacteristicZero

variable {K : Type*} [Field K] [CharZero K]

/-- The source coefficient is constant on the actual `a`-chart. -/
theorem coefficient_chartA_eq_C
    (D : Derivation K (DeterminantRing.C K) (DeterminantRing.C K))
    (hD : ∀ z : DeterminantRing.C K, ∃ n : ℕ,
      (D : DeterminantRing.C K → DeterminantRing.C K)^[n] z = 0)
    (ha : D (a K) = 0) (hd : D (d K) = 0) (hu : D (u K) = 0) :
    chartMapA K (coefficient D) =
      Polynomial.C ((chartMapA K (coefficient D)).coeff 0) := by
  let : IsDomain (BaseAway K 0) :=
    IsLocalization.Away.isDomain (BaseAway K 0) (MvPolynomial.X_ne_zero (R := K) (0 : Fin 3))
  let : CharZero (BaseAway K 0) :=
    charZero_of_injective_algebraMap (algebraMap K (BaseAway K 0)).injective
  let : IsLocalization.Away (baseMap (MvPolynomial.X 0 : Base K)) (AwayA K) := by
    rw [baseMap_X0]
    infer_instance
  have h := ChartLNDConstant.chart_coefficient_eq_C
    (baseMap (k := K)) (MvPolynomial.X 0) D hD
    (annihilates_baseMap D ha hd hu) (chartEquivA K)
    (fun r => by
      change toChartA K (algebraMap (DeterminantRing.C K) (AwayA K) (baseMap r)) = _
      simp only [toChartA_algebraMap, chartMapA_baseMap])
    (b K) (coefficient D)
    (by
      change toChartA K (algebraMap (DeterminantRing.C K) (AwayA K) (b K)) = _
      simp only [toChartA_algebraMap, chartMapA_b])
    (by simpa only [baseMap_X0] using (coefficient_equations D ha hd).1)
  change toChartA K (algebraMap (DeterminantRing.C K) (AwayA K) (coefficient D)) =
    Polynomial.C ((toChartA K
      (algebraMap (DeterminantRing.C K) (AwayA K) (coefficient D))).coeff 0) at h
  simpa only [toChartA_algebraMap] using h

/-- The same source coefficient is constant on the actual `d`-chart. -/
theorem coefficient_chartD_eq_C
    (D : Derivation K (DeterminantRing.C K) (DeterminantRing.C K))
    (hD : ∀ z : DeterminantRing.C K, ∃ n : ℕ,
      (D : DeterminantRing.C K → DeterminantRing.C K)^[n] z = 0)
    (ha : D (a K) = 0) (hd : D (d K) = 0) (hu : D (u K) = 0) :
    chartMapD K (coefficient D) =
      Polynomial.C ((chartMapD K (coefficient D)).coeff 0) := by
  let : IsDomain (BaseAway K 1) :=
    IsLocalization.Away.isDomain (BaseAway K 1) (MvPolynomial.X_ne_zero (R := K) (1 : Fin 3))
  let : CharZero (BaseAway K 1) :=
    charZero_of_injective_algebraMap (algebraMap K (BaseAway K 1)).injective
  let : IsLocalization.Away (baseMap (MvPolynomial.X 1 : Base K)) (AwayD K) := by
    rw [baseMap_X1]
    infer_instance
  have h := ChartLNDConstant.chart_coefficient_eq_C
    (baseMap (k := K)) (MvPolynomial.X 1) D hD
    (annihilates_baseMap D ha hd hu) (chartEquivD K)
    (fun r => by
      change toChartD K (algebraMap (DeterminantRing.C K) (AwayD K) (baseMap r)) = _
      simp only [toChartD_algebraMap, chartMapD_baseMap])
    (c K) (coefficient D)
    (by
      change toChartD K (algebraMap (DeterminantRing.C K) (AwayD K) (c K)) = _
      simp only [toChartD_algebraMap, chartMapD_c])
    (by simpa only [baseMap_X1] using (coefficient_equations D ha hd).2)
  change toChartD K (algebraMap (DeterminantRing.C K) (AwayD K) (coefficient D)) =
    Polynomial.C ((toChartD K
      (algebraMap (DeterminantRing.C K) (AwayD K) (coefficient D))).coeff 0) at h
  simpa only [toChartD_algebraMap] using h

/-- Every vertical LND on the exact determinant hypersurface has a
polynomial coefficient in the three independent variables `a,d,u`. -/
theorem exists_polynomial_coefficient
    (D : Derivation K (DeterminantRing.C K) (DeterminantRing.C K))
    (hD : ∀ z : DeterminantRing.C K, ∃ n : ℕ,
      (D : DeterminantRing.C K → DeterminantRing.C K)^[n] z = 0)
    (ha : D (a K) = 0) (hd : D (d K) = 0) (hu : D (u K) = 0) :
    ∃ r : Base K, baseMap r = coefficient D :=
  exists_base_of_constant_charts K (coefficient_chartA_eq_C D hD ha hd hu)
    (coefficient_chartD_eq_C D hD ha hd hu)

/-- Subalgebra-membership form of the polynomial-coefficient result. -/
theorem coefficient_mem_baseRange
    (D : Derivation K (DeterminantRing.C K) (DeterminantRing.C K))
    (hD : ∀ z : DeterminantRing.C K, ∃ n : ℕ,
      (D : DeterminantRing.C K → DeterminantRing.C K)^[n] z = 0)
    (ha : D (a K) = 0) (hd : D (d K) = 0) (hu : D (u K) = 0) :
    coefficient D ∈ (baseMap (k := K)).range :=
  exists_polynomial_coefficient D hD ha hd hu

end CharacteristicZero

end StableCoordinate.VerticalLND

end

end OAI
end
end

section
section
namespace OAI

/-!
# Rigidity of the weighted determinant hypersurface

This is Proposition `prop:rigidity` of Section 5 of the paper,
on the actual quotient `k[a,d,b,c,u]/(ac-bd-1)`, with the two actual quotient
gradings and the exact element `v = a^3*b + a^2*u^2 - d^2`.

All intermediate existence and regularity claims are proved: the leading
locally nilpotent component, factorial closure, the two localized polynomial
charts, the two-denominator intersection, and the negative-weight obstruction.
There is no domain, chart, polynomiality, or auxiliary-grading hypothesis in
the final statement.
-/

namespace StableCoordinate.Obstruction

variable (k : Type*) [Field k] [CharZero k]

/-- A locally nilpotent derivation preserving the source fiber weights and
annihilating the source element `v` is zero. -/
theorem weight_preserving_lnd_killing_v_eq_zero
    (D : Derivation k (C k) (C k))
    (hln : IsLocallyNilpotent D)
    (hpres : ∀ (n : ℤ) (x : C k), x ∈ fiberPiece k n → D x ∈ fiberPiece k n)
    (hv : D (v k) = 0) : D = 0 := by
  by_contra hD
  obtain ⟨E, hE, hnil, hgraded, ha, hd, hu⟩ :=
    exists_nonzero_lnd_fixing_a_d_u k D hD hln hpres hv
  exact hE (DeterminantRing.derivation_eq_zero_of_fixed_base_and_coefficient_mem k E
    ha hd hu hgraded (VerticalLND.coefficient_mem_baseRange E hnil ha hd hu))

/-- The nonexistence form of `prop:rigidity`, retaining every derivation in
the quantifier rather than restricting to explicitly constructed actions. -/
theorem no_nonzero_lnd_preserving_fiber_weights_killing_v :
    ¬ ∃ D : Derivation k (C k) (C k), D ≠ 0 ∧ IsLocallyNilpotent D ∧
      (∀ (n : ℤ) (x : C k), x ∈ fiberPiece k n → D x ∈ fiberPiece k n) ∧
      D (v k) = 0 := by
  rintro ⟨D, hD, hln, hpres, hv⟩
  exact hD (weight_preserving_lnd_killing_v_eq_zero k D hln hpres hv)

end StableCoordinate.Obstruction

end OAI
end
end

section
section
namespace OAI

/-!
# The exact polynomial is not a coordinate in four variables

The sole temporary hypothesis is that the literal polynomial `f` is sent to
the first variable by a complex algebra automorphism.  The proved separated
filtration and associated-graded construction then produce a nonzero locally
nilpotent derivation on the actual quadric with a nonzero invariant in its
center ideal.  The proved normalized determinant lift carries this to a
nonzero weight-preserving locally nilpotent derivation annihilating `v`, in
contradiction with the proved rigidity theorem.  No auxiliary construction
or existence hypothesis remains in this statement.
-/

namespace StableCoordinate

/-- No complex algebra automorphism of the four-variable polynomial ring
sends the specified degree-five polynomial to the first variable. -/
theorem f_not_coordinate : ¬ IsCoordinate (by decide : 0 < 4) f := by
  intro hf
  obtain ⟨E, hE, hE0, hInv⟩ := CoordinateToQuadric.f_coordinate_produces_quadric_lnd hf
  exact Obstruction.no_nonzero_lnd_preserving_fiber_weights_killing_v ℂ
    (Obstruction.exists_nonzero_weight_preserving_lnd_killing_v E hE hE0 hInv)

end StableCoordinate

end OAI
end
end

section
section
namespace OAI

/-!
# The stable noncoordinate polynomial and its fibers

The degree-five polynomial becomes a coordinate after adjoining one variable
but is not a coordinate in four variables. Every complex fiber is affine
three-space and has a nonrectifiable embedding in affine four-space.
-/

namespace StableCoordinate

/-- The exact polynomial has degree five, is one-stable, and is not a
coordinate in its original four-variable polynomial algebra. -/
theorem polynomial_package : PolynomialPackage :=
  ⟨f_totalDegree, f_isOneStableCoordinate, f_not_coordinate⟩

/-- Every complex fiber is affine three-space and its embedding in affine
four-space is nonrectifiable. -/
theorem fiber_package : FiberPackage :=
  fiberPackage_of_noncoordinate f_not_coordinate

/-- Both complete principal groups, with every required quantifier. -/
theorem principal_package_oai : PrincipalPackage :=
  ⟨polynomial_package, fiber_package⟩

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

end StableCoordinate

end OAI
end
end

theorem solution : type_of% @OAI.StableCoordinate.principal_package_oai := @OAI.StableCoordinate.principal_package_oai
