-- Prove2me | Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
-- name    : BrownOzawa_IntoMatrices
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T21:58:53.858833+00:00
-- url     : https://prove2.me/theorems/6f8771c2-dec3-59b9-bded-0e23b8009889
-- title:
--   The functional $\widehat\varphi$ on $M_n(A)$ for a linear map $\varphi\colon A\to M_n(\mathbb C)$
-- statement:
--   Let $A$ be a C$^*$-algebra and $n$, $k$ finite index types.
--
--   1. `flattenEquiv` is the $*$-ring isomorphism $M_k(M_n(\mathbb C))\cong M_{k\times n}(\mathbb C)$ that forgets the block structure.
--   2. `hat φ` is the linear functional $\widehat\varphi\colon M_n(A)\to\mathbb C$ attached to a linear map $\varphi\colon A\to M_n(\mathbb C)$,
--   $$\widehat\varphi\big([a_{ij}]\big)=\sum_{i,j=1}^n \varphi(a_{ij})_{ij},$$
--   where $\varphi(a_{ij})_{ij}$ is the $(i,j)$ entry of the matrix $\varphi(a_{ij})$.
--
--   The characterization of completely positive maps $A\to M_n(\mathbb C)$ by positivity of $\widehat\varphi$ (Proposition 1.5.14) is stated in terms of `hat`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.5.14, p. 16. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

/-!
# Completely positive maps into matrix algebras (Brown–Ozawa, Proposition 1.5.14)

For a linear map `φ : A → Mₙ(ℂ)` define the functional `φ̂ : Mₙ(A) → ℂ`,
`φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. Then `φ` is completely positive iff `φ̂` is positive
(`BrownOzawa.exists_cp_iff_hat_nonneg`).

The book's proof of the "if" direction uses the GNS representation of `φ̂`. The proof here is
algebraic. A matrix `X ∈ Mₖ(Mₙ(ℂ))` is positive iff `∑ v̄ₚᵢ (Xₚq)ᵢⱼ v_qj ≥ 0` for all vectors `v`
(`BrownOzawa.cstarMatrix_nonneg_iff`, through `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)`). For `M = s⋆s ∈ Mₖ(A)`
that sum for `φₖ(M)` equals `φ̂(Y)` with `Y = ∑ₗ [tₗᵢ⋆ tₗⱼ]ᵢⱼ ≥ 0`, `tₗᵢ = ∑ₚ vₚᵢ sₗₚ`.
-/

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

namespace BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-! ### `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)` as ordered ⋆-rings -/

/-- Flattening a block matrix, as a ⋆-ring isomorphism. -/
def flattenEquiv : CStarMatrix k k (CStarMatrix n n ℂ) ≃⋆+* Matrix (k × n) (k × n) ℂ where
  toFun X := fun x y => X x.1 y.1 x.2 y.2
  invFun Y := fun p q => fun i j => Y (p, i) (q, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' X Y := by
    ext x y
    change (X * Y) x.1 y.1 x.2 y.2 = ∑ z : k × n, X x.1 z.1 x.2 z.2 * Y z.1 y.1 z.2 y.2
    rw [Fintype.sum_prod_type, CStarMatrix.mul_apply, CStarMatrix.sum_apply']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [CStarMatrix.mul_apply]
  map_star' X := by
    ext x y
    simp only [CStarMatrix.star_apply]
    rfl





/-! ### The functional `φ̂` -/

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. -/
def hat (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) : CStarMatrix n n A →ₗ[ℂ] ℂ where
  toFun a := ∑ i, ∑ j, φ (a i j) i j
  map_add' a b := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change φ (a i j + b i j) i j = _
    rw [map_add]
    rfl
  map_smul' c a := by
    simp only [Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change φ (c • a i j) i j = _
    rw [map_smul]
    rfl







end BrownOzawa


