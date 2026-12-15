-- Prove2me | Definitions.hex_48.hex_5c.Def_BrownOzawa_OperatorSystem
-- name    : BrownOzawa_OperatorSystem
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:53:15.773413+00:00
-- url     : https://prove2.me/theorems/485c228e-87bc-57ce-aeae-7db65a1df4a5
-- title:
--   Operator systems, $M_m(E)$, completely positive maps on operator systems, and $\hat\varphi$
-- statement:
--   Let $A$ be a unital C$^*$-algebra.
--
--   1. `IsOperatorSystem E` says that the complex subspace $E\subseteq A$ is an *operator system*: $1\in E$ and $x^*\in E$ whenever $x\in E$. For such $E$, `hE.one` is $1$ as an element of $E$ and `hE.star' x` is $x^*$ as an element of $E$.
--   2. `IsCompletelyPositiveOn φ` says that a linear map $\varphi\colon E\to M_m(\mathbb C)$ is completely positive: for every $k$ and every $X\in M_k(E)$ that is positive as an element of $M_k(A)$, the matrix $[\varphi(x_{ij})]\in M_k(M_m(\mathbb C))$ is positive.
--   3. `matrices E m` is $M_m(E)$ as a subspace of $M_m(A)$; it is again an operator system.
--   4. `hatOn φ` is the functional $\hat\varphi\colon M_m(E)\to\mathbb C$, $\hat\varphi([x_{ij}])=\sum_{i,j}\varphi(x_{ij})_{ij}$.
--   5. `unitL i j a` is the matrix $a\,e_{ij}\in M_m(A)$, and `ofFunctional F` is the map $A\to M_m(\mathbb C)$, $a\mapsto[F(a\,e_{ij})]_{ij}$, for a functional $F$ on $M_m(A)$.
--
--   **Formalization Note** Matrices over $A$ are Mathlib's `CStarMatrix`, with its C$^*$-algebra order.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Lemma 1.5.15 and Corollary 1.5.16, pp. 16-17. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

/-!
# Positive maps on operator systems (Brown–Ozawa, Lemma 1.5.15 and Corollary 1.5.16)

An *operator subsystem* of a unital C⋆-algebra `A` is a self-adjoint subspace `E ⊆ A` containing
the unit.

* `BrownOzawa.IsOperatorSystem.norm_eq_map_one` (**Lemma 1.5.15**): a positive linear functional
  `ψ : E → ℂ` has `‖ψ‖ = ψ(1)`, and `norm_eq_extension_nonneg`: any norm-preserving extension
  of `ψ` to `A` is positive.
* `BrownOzawa.IsOperatorSystem.exists_positive_extension` (Krein's extension theorem): every
  positive functional on `E` extends to a positive functional on `A`.
* `BrownOzawa.IsOperatorSystem.exists_cp_extension` (**Corollary 1.5.16**): every completely
  positive map `φ : E → Mₙ(ℂ)` extends to a completely positive map `A → Mₙ(ℂ)`.

The proofs follow the book. For 1.5.15: a positive functional takes real values on self-adjoint
elements (`h = ‖h‖ 1 - (‖h‖ 1 - h)`), hence satisfies `ψ(x⋆) = conj ψ(x)`; after rotating `x`
by a unimodular scalar, `|ψ(x)| = ψ((x + x⋆)/2) ≤ ψ(1) ‖x‖`. For 1.5.16: `φ̂` is positive on the
operator system `Mₙ(E) ⊆ Mₙ(A)`, extends by Krein's theorem to a positive functional `F` on
`Mₙ(A)`, and `F = ψ̂` for the map `ψ(a)ᵢⱼ = F(a eᵢⱼ)`, which is completely positive by
Proposition 1.5.14.
-/

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

namespace BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An operator subsystem of a unital C⋆-algebra: a self-adjoint subspace containing `1`. -/
structure IsOperatorSystem (E : Submodule ℂ A) : Prop where
  one_mem : (1 : A) ∈ E
  star_mem : ∀ {x : A}, x ∈ E → star x ∈ E

namespace IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)

/-- The unit, as an element of `E`. -/
def one : E := ⟨1, hE.one_mem⟩

/-- The adjoint, as a map on `E`. -/
def star' (x : E) : E := ⟨star (x : A), hE.star_mem x.2⟩




section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ











end













/-! ### Corollary 1.5.16 -/

section

variable {m : ℕ}

/-- A linear map `φ : E → Mₘ(ℂ)` on an operator system is *completely positive* if each
amplification `φₖ : Mₖ(E) → Mₖ(Mₘ(ℂ))` sends positive matrices (positive in `Mₖ(A)`) to positive
matrices. -/
def IsCompletelyPositiveOn (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) A) (hX : ∀ i j, X i j ∈ E), 0 ≤ X →
    0 ≤ (CStarMatrix.ofMatrix fun i j => φ ⟨X i j, hX i j⟩ :
      CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin m) (Fin m) ℂ))

variable (E m) in
/-- `Mₘ(E)`, as a subspace of `Mₘ(A)`. -/
def matrices : Submodule ℂ (CStarMatrix (Fin m) (Fin m) A) where
  carrier := {X | ∀ i j, X i j ∈ E}
  add_mem' hX hY i j := E.add_mem (hX i j) (hY i j)
  zero_mem' _ _ := E.zero_mem
  smul_mem' c _ hX i j := E.smul_mem c (hX i j)



/-- `φ̂(X) = ∑ᵢⱼ φ(xᵢⱼ)ᵢⱼ` on `Mₘ(E)`. -/
def hatOn (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) : matrices E m →ₗ[ℂ] ℂ where
  toFun X := ∑ i, ∑ j, φ ⟨(X : CStarMatrix (Fin m) (Fin m) A) i j, X.2 i j⟩ i j
  map_add' X Y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← CStarMatrix.add_apply, ← map_add]
    rfl
  map_smul' c X := by
    simp only [Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← CStarMatrix.smul_apply, ← map_smul]
    rfl





/-- The matrix `a eᵢⱼ ∈ Mₘ(A)`. -/
def unitL (i j : Fin m) : A →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) A where
  toFun a := CStarMatrix.ofMatrix fun p q => if p = i ∧ q = j then a else 0
  map_add' a b := CStarMatrix.ext fun p q => by
    change (if _ then a + b else 0) = (if _ then a else 0) + (if _ then b else 0)
    split_ifs <;> simp
  map_smul' c a := CStarMatrix.ext fun p q => by
    change (if _ then c • a else 0) = c • (if _ then a else 0)
    split_ifs <;> simp





/-- The map `a ↦ [F(a eᵢⱼ)]ᵢⱼ` attached to a functional `F` on `Mₘ(A)`. -/
def ofFunctional (F : CStarMatrix (Fin m) (Fin m) A →ₗ[ℂ] ℂ) :
    A →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ where
  toFun a := CStarMatrix.ofMatrix fun i j => F (unitL i j a)
  map_add' a b := CStarMatrix.ext fun i j => by
    change F (unitL i j (a + b)) = F (unitL i j a) + F (unitL i j b)
    rw [map_add, map_add]
  map_smul' c a := CStarMatrix.ext fun i j => by
    change F (unitL i j (c • a)) = c • F (unitL i j a)
    rw [map_smul, map_smul]





end

end IsOperatorSystem

end BrownOzawa


