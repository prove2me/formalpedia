-- Prove2me | Definitions.hex_b2.hex_60.Def_ClassicalSimQ_Ray
-- name    : ClassicalSimQ_Ray
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:55.111577+00:00
-- url     : https://prove2.me/theorems/b2604f4b-39f2-50e4-9c7b-30f35c4920f9
-- title:
--   Rays of $\mathbb C^n$ as rank-one projectors, fidelity, binary measurements
-- statement:
--   A pure state of $\mathbb C^n$ is a ray $x\in\mathbb{CP}^{n-1}$, identified with the rank-one orthogonal projector $P_x=|x\rangle\langle x|$; the set of such projectors (Hermitian, idempotent, trace one) carries its Borel σ-algebra. For a nonzero vector $z$, $[z]$ is the ray it spans, with projector $zz^\dagger/\langle z|z\rangle$. The **fidelity** of two rays is
--   $$
--   f(x,y)=\operatorname{tr}(P_xP_y)=|\langle x|y\rangle|^2,
--   $$
--   and for a unit vector $h$ the overlap $\langle h|P_x|h\rangle=|\langle x|h\rangle|^2$. Every ray $y$ gives the binary measurement $M_y=\{P_y,\mathbb 1-P_y\}$, outcome $0$ for $P_y$, so that $p_Q(0\mid x,y)=f(x,y)$ and $p_Q(1\mid x,y)=1-f(x,y)$.
--
--   These are the restricted preparations and measurements used in the impossibility proofs (App. B.2, C.3) and in the qutrit protocol (App. D.1).
--
--   **Formalization Note** `Ray n` is the subtype of rank-one projectors; the paper's $\mathbb{CP}^d$ is `Ray (d+1)`. `rayOf z` is $[z]$ for $z\ne0$ and a fixed junk ray for $z=0$ (never used by the statements). `ovl x h` is $\operatorname{Re}\langle h|P_x|h\rangle$.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. B.2-B.3.1, p. 17, Eqs. (69)-(75)

import Mathlib

open Matrix
open scoped ComplexOrder

namespace ClassicalSimQ

/-!
# Rays of `ℂ^n` as rank-one projectors (App. B.2, Eqs. (69)–(74))

de Gois, Santos and Vieira, arXiv:2609.04182v1, App. B.2–B.3.1, p. 17.

A pure state of `ℂ^n` is a ray `x ∈ ℂP^{n-1}`, identified with the rank-one orthogonal projector
`P_x = |x⟩⟨x|` (Eq. (69)): "ℂP³ can be identified with the set of rank-one orthogonal projectors on
ℂ⁴". So `Ray n` is the set of Hermitian idempotent `n × n` matrices of trace one, with the subspace
topology and its Borel σ-algebra.

* `rayOf z` is the ray `[z]` spanned by a nonzero vector `z`, i.e. the projector
  `z z† / ⟨z|z⟩` (for `z = 0` it is a fixed junk ray, never used by the statements).
* `fid x y = tr(P_x P_y) = |⟨x|y⟩|²` is the fidelity of Eq. (74).
* `ovl x h = ⟨h|P_x|h⟩`; for a unit vector `h` this is `|⟨x|h⟩|²`.
* `binMeas P` is the binary measurement `{P, 1 − P}` of Eq. (70) (outcome `0` ↦ `P`).

**Formalization Note.** The paper's `ℂP^d` is `Ray (d + 1)`. A ray is its projector, so every
function of rays is automatically independent of the unit-vector representative.
-/

/-- The rank-one orthogonal projectors on `ℂ^n`: Hermitian, idempotent, trace one. These are the
rays `x ∈ ℂP^{n-1}` via `x ↦ P_x = |x⟩⟨x|` (Eq. (69)). -/
abbrev Ray (n : ℕ) : Type :=
  {P : Matrix (Fin n) (Fin n) ℂ // P.IsHermitian ∧ P * P = P ∧ P.trace = 1}

/-- `ℂP^{n-1}` carries its Borel σ-algebra. -/
noncomputable instance instMeasurableSpaceRay (n : ℕ) : MeasurableSpace (Ray n) := borel _

instance instBorelSpaceRay (n : ℕ) : BorelSpace (Ray n) := ⟨rfl⟩

/-- The projector `z z† / ⟨z|z⟩` onto the line spanned by `z`. -/
noncomputable def projOf {n : ℕ} (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (star z ⬝ᵥ z)⁻¹ • vecMulVec z (star z)

theorem projOf_mem {n : ℕ} (z : Fin n → ℂ) (hz : z ≠ 0) :
    (projOf z).IsHermitian ∧ projOf z * projOf z = projOf z ∧ (projOf z).trace = 1 := by
  have hs : star z ⬝ᵥ z ≠ 0 := fun h => hz (dotProduct_star_self_eq_zero.1 h)
  have hstar : star (star z ⬝ᵥ z) = star z ⬝ᵥ z :=
    (star_dotProduct z z).symm
  refine ⟨?_, ?_, ?_⟩
  · unfold projOf
    rw [IsHermitian, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀, hstar]
  · unfold projOf
    rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
    congr 1
    field_simp
  · unfold projOf
    rw [trace_smul, trace_vecMulVec, smul_eq_mul, dotProduct_comm z (star z), inv_mul_cancel₀ hs]

/-- The basis vector `|0⟩` of `ℂ^{n+1}`. -/
def ket0 (n : ℕ) : Fin (n + 1) → ℂ := Pi.single 0 1

theorem ket0_ne_zero (n : ℕ) : ket0 n ≠ 0 := by
  intro h
  have := congr_fun h 0
  simp [ket0] at this

/-- The ray `[z]` spanned by `z` (Eq. (76): "`[|v⟩]` denotes the ray spanned by the nonzero vector
`|v⟩`"); for `z = 0` the junk value `[|0⟩]`. -/
noncomputable def rayOf {n : ℕ} (z : Fin (n + 1) → ℂ) : Ray (n + 1) :=
  if hz : z ≠ 0 then ⟨projOf z, projOf_mem z hz⟩
  else ⟨projOf (ket0 n), projOf_mem _ (ket0_ne_zero n)⟩

/-- The fidelity `f(x, y) = tr(P_x P_y) = |⟨x|y⟩|²` (Eq. (74)). -/
noncomputable def fid {n : ℕ} (x y : Ray n) : ℝ := (x.1 * y.1).trace.re

/-- `ovl x h = ⟨h|P_x|h⟩`, equal to `|⟨x|h⟩|²` for a unit vector `h`. -/
noncomputable def ovl {n : ℕ} (x : Ray n) (h : Fin n → ℂ) : ℝ := (star h ⬝ᵥ (x.1 *ᵥ h)).re

/-- The binary measurement `{P, 1 − P}` (Eq. (70)): outcome `0` is the effect `P`, outcome `1` is
`1 − P`. -/
def binMeas {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (b : Fin 2) : Matrix (Fin n) (Fin n) ℂ :=
  if b = 0 then P else 1 - P

end ClassicalSimQ


