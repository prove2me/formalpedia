-- Prove2me | Definitions.hex_fb.hex_61.Def_ConstTimeSurgeryHGP_TensorProduct
-- name    : ConstTimeSurgeryHGP_TensorProduct
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:53.104485+00:00
-- url     : https://prove2.me/theorems/fb61b12f-8caa-5fb5-97e8-b8ede327e05f
-- title:
--   Tensor product complexes, hypergraph products and two-term classical complexes
-- statement:
--   For based complexes $C_\bullet$, $D_\bullet$ over $\mathbb F_2$ the **tensor product** $(C\otimes D)_\bullet$ (Definition 3) has
--
--   $$
--   (C\otimes D)_k=\bigoplus_{p+q=k}C_p\otimes D_q,\qquad \partial(c\otimes d)=\partial_C c\otimes d+c\otimes\partial_D d,
--   $$
--
--   the sign $(-1)^p$ being $1$ over $\mathbb F_2$; its basis consists of the products of basis vectors. When $C_\bullet=C_1\to C_0$ and $D_\bullet=D_1\to D_0$ are two-term complexes of classical codes, $(C\otimes D)_\bullet$ is the **hypergraph product code** (Definition 4): $Z$-checks $C_1\otimes D_1$, qubits $(C_1\otimes D_0)\oplus(C_0\otimes D_1)$, $X$-checks $C_0\otimes D_0$.
--
--   A chain map $f:A_\bullet\to C_\bullet$ induces the chain map $f\otimes\mathrm{id}_D:(A\otimes D)_\bullet\to(C\otimes D)_\bullet$. For vectors $u$ of $C_\bullet$ and $v$ of $D_\bullet$, $u\otimes v$ denotes the product vector. A parity-check matrix $H:\mathbb F_2^X\to\mathbb F_2^Y$ defines the **two-term complex** $C_1=\mathbb F_2^X\xrightarrow{H}C_0=\mathbb F_2^Y$ (bits in degree 1, checks in degree 0).
--
--   These constructions produce the base code $(C\otimes D)_\bullet$ and the lifted ancilla complexes $(G[i]\otimes D)_\bullet$ of the mission.
--
--   **Formalization Note** `tensor C D` has basis `C.Cell × D.Cell`, degree the sum of degrees, and boundary matrix $\partial_C\otimes I+I\otimes\partial_D$ (Kronecker products). `ChainMap.tensorId f D` has matrix $f\otimes I$. `tensorVec u v` is the product vector, `classicalComplex H` the two-term complex of $H$.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Definition 3 (eqs. (24)-(25)), p. 8-9; Definition 4 (eqs. (26)-(28)), p. 9; eq. (42), p. 10

import Mathlib
import Definitions.hex_0f.hex_c8.Def_ConstTimeSurgeryHGP_BasedComplex

/-!
Tensor products of based complexes and two-term (classical) complexes
(arXiv:2603.02157v1, Definitions 3 and 4, eqs. (24)-(28), pp. 8-9; eq. (42), p. 10).
-/

open scoped Kronecker

namespace ConstTimeSurgeryHGP

/-- The tensor product complex `(C ⊗ D)•` (Definition 3): `(C ⊗ D)_k = ⊕_{p+q=k} C_p ⊗ D_q`
with basis the pairs of basis cells, and `∂(c ⊗ d) = ∂c ⊗ d + c ⊗ ∂d` (eq. (25); the sign
`(-1)^p` is `1` over `𝔽₂`).  The boundary matrix is `∂_C ⊗ I + I ⊗ ∂_D`. -/
def tensor (C D : BasedComplex) : BasedComplex where
  Cell := C.Cell × D.Cell
  deg p := C.deg p.1 + D.deg p.2
  bd := C.bd ⊗ₖ (1 : Matrix D.Cell D.Cell (ZMod 2)) + (1 : Matrix C.Cell C.Cell (ZMod 2)) ⊗ₖ D.bd
  bd_deg := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply] at h
    by_cases hb : b = b'
    · subst hb
      by_cases ha : a = a'
      · subst ha
        exfalso
        have h1 : C.bd a a = 0 := by
          by_contra hc; have := C.bd_deg a a hc; omega
        have h2 : D.bd b b = 0 := by
          by_contra hc; have := D.bd_deg b b hc; omega
        simp [h1, h2] at h
      · simp only [ha, if_true, if_false, mul_one, zero_mul, add_zero] at h
        have := C.bd_deg a a' h
        dsimp only; omega
    · by_cases ha : a = a'
      · subst ha
        simp only [hb, if_true, if_false, mul_zero, one_mul, zero_add] at h
        have := D.bd_deg b b' h
        dsimp only; omega
      · simp [ha, hb] at h
  bd_sq := by
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      C.bd_sq, D.bd_sq, Matrix.zero_kronecker, Matrix.kronecker_zero, zero_add, add_zero]
    ext i j; exact CharTwo.add_self_eq_zero _

/-- The product vector `u ⊗ v` on the basis of `(C ⊗ D)•`. -/
def tensorVec {C D : BasedComplex} (u : C.Cell → ZMod 2) (v : D.Cell → ZMod 2) :
    (tensor C D).Cell → ZMod 2 :=
  fun p => u p.1 * v p.2

/-- The chain map `f ⊗ id_D : (A ⊗ D)• → (C ⊗ D)•` induced by `f : A• → C•` (eq. (42)). -/
def ChainMap.tensorId {A C : BasedComplex} (f : ChainMap A C) (D : BasedComplex) :
    ChainMap (tensor A D) (tensor C D) where
  mat := f.mat ⊗ₖ (1 : Matrix D.Cell D.Cell (ZMod 2))
  mat_deg := by
    rintro ⟨c, b⟩ ⟨a, b'⟩ h
    simp only [Matrix.kronecker_apply, Matrix.one_apply] at h
    by_cases hb : b = b'
    · subst hb
      simp only [if_true, mul_one] at h
      have := f.mat_deg c a h
      simp only [tensor]; omega
    · simp [hb] at h
  comm := by
    show (C.bd ⊗ₖ (1 : Matrix D.Cell D.Cell (ZMod 2)) + (1 : Matrix C.Cell C.Cell (ZMod 2)) ⊗ₖ D.bd) *
        (f.mat ⊗ₖ (1 : Matrix D.Cell D.Cell (ZMod 2))) =
      (f.mat ⊗ₖ (1 : Matrix D.Cell D.Cell (ZMod 2))) *
        (A.bd ⊗ₖ (1 : Matrix D.Cell D.Cell (ZMod 2)) + (1 : Matrix A.Cell A.Cell (ZMod 2)) ⊗ₖ D.bd)
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      f.comm]

/-- The two-term complex `C• = C_1 → C_0` of a classical code with parity-check matrix
`H : 𝔽₂^X → 𝔽₂^Y` (bits `X` in degree 1, checks `Y` in degree 0, `∂_C = H`). -/
def classicalComplex {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (H : Matrix Y X (ZMod 2)) : BasedComplex where
  Cell := X ⊕ Y
  deg := Sum.elim (fun _ => 1) (fun _ => 0)
  bd := Matrix.fromBlocks 0 0 H 0
  bd_deg := by
    rintro (x | y) (x' | y') h <;> simp at h ⊢
  bd_sq := by
    rw [Matrix.fromBlocks_multiply]
    simp

end ConstTimeSurgeryHGP


