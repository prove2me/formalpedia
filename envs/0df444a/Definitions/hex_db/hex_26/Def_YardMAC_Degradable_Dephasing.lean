-- Prove2me | Definitions.hex_db.hex_26.Def_YardMAC_Degradable_Dephasing
-- name    : YardMAC_Degradable_Dephasing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:39.392706+00:00
-- url     : https://prove2.me/theorems/db26be68-0b3a-526e-ba64-ec75924427d7
-- title:
--   Generalized dephasing channels, complete dephasing $\Delta$, operator-sum matrices and the maximally entangled state
-- statement:
--   A $d$-level system is indexed by a finite set $X$ ($d=|X|$). An orthonormal basis $\{|x\rangle\}$ is the family of columns of a unitary matrix $V$.
--
--   * $|x\rangle\langle x|$ is the projector onto the $x$-th basis vector $Ve_x$.
--   * **Complete dephasing** in the basis $V$ (pp. 128–129): $\Delta(\rho)=\sum_x\langle x|\rho|x\rangle\,|x\rangle\langle x|$.
--   * The **isometric extension of a generalized dephasing channel** (p. 127): $U=\sum_x|x\rangle_B|\varphi_x\rangle_E\langle x|_{A'}$, where $|x\rangle_{A'}=V_ae_x$ is the dephasing basis of $A'$, $|x\rangle_B=V_be_x$ the corresponding basis of $B$, and $\varphi_x\in\mathbb C^E$; that is, $\langle b,e|U|a\rangle=\sum_x(V_b)_{bx}(\varphi_x)_e\overline{(V_a)_{ax}}$.
--   * The **operator-sum matrices** of an isometric extension $U:A'\to BE$ (p. 128): $N_e=(\langle e|_E\otimes1_B)U$, $(N_e)_{ba}=\langle b,e|U|a\rangle$.
--   * A **generalized dephasing channel** on $\mathbb C^X$ (input and output identified, pp. 126–127) is a map $\mathcal N$ for which some orthonormal basis satisfies $\mathcal N(|x\rangle\langle x|)=|x\rangle\langle x|$ for every $x$.
--   * The **maximally entangled state** (p. 47) $|\Phi\rangle_{AB}=k^{-1/2}\sum_{i=1}^k|i\rangle_A|i\rangle_B$ on $\{1,\dots,k\}^2$.
--
--   **Formalization Note** Built on `YardMAC.Degradable.Channels`. Sanity checks: in the computational basis $\Delta$ keeps exactly the diagonal and the operator-sum matrices of $U$ are diagonal with entries $\langle e|\varphi_x\rangle$.
-- source:
--   arXiv:quant-ph/0506050v1, Section 9.3 (generalized dephasing channels), pp. 126–129; Property (§3.4, maximally entangled state), p. 47

import Mathlib
import Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels

/-!
# Generalized dephasing channels, complete dephasing, operator-sum matrices, the maximally
# entangled state (Yard, arXiv:quant-ph/0506050v1, §9.3, pp. 126–129, PDF 135–138; §3.4, p. 47)

A `d`-level system is indexed by a finite type `X` (`|A′| = |B| = d = |X|`). An orthonormal basis
`{|x⟩}` of `ℂ^X` is the family of columns of a unitary matrix `V ∈ U(X)`: `|x⟩ = V e_x`.
-/

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms
open scoped ComplexConjugate Matrix

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]

/-- The projector `|x⟩⟨x|` onto the `x`-th basis vector `|x⟩ = V e_x` (the `x`-th column of `V`). -/
def basisProj (V : Matrix X X ℂ) (x : X) : Matrix X X ℂ :=
  Matrix.of fun i j => V i x * conj (V j x)

/-- Complete dephasing `∆` in the basis `{|x⟩ = V e_x}` (p. 128–129, PDF 137–138):
`∆(ρ) = ∑ₓ ⟨x|ρ|x⟩ |x⟩⟨x|`, i.e. every off-diagonal matrix element in that basis is set to `0`
(`⟨x|ρ|x⟩ = (V† ρ V)ₓₓ`). -/
def dephase (V : Matrix X X ℂ) (ρ : Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ x, (Vᴴ * ρ * V) x x • basisProj V x

/-- The isometric extension of a generalized dephasing channel, p. 127 (PDF 136):
`U = ∑ₓ |x⟩_B |φₓ⟩_E ⟨x|_{A′} : A′ → BE`, with the dephasing basis `|x⟩_{A′} = Va e_x` of `A′`,
the corresponding basis `|x⟩_B = Vb e_x` of `B`, and environment vectors `φₓ ∈ ℂ^E`:
`⟨b, e|U|a⟩ = ∑ₓ (Vb)_{b x} (φₓ)_e conj((Va)_{a x})`. -/
def dephasingIso (Va Vb : Matrix X X ℂ) (φ : X → E → ℂ) : Matrix (X × E) X ℂ :=
  Matrix.of fun be a => ∑ x, Vb be.1 x * φ x be.2 * conj (Va a x)

/-- The operator-sum matrices read off from an isometric extension `U : A′ → BE`
(p. 128, PDF 137): `N_e = (⟨e|_E ⊗ 1_B) U`, `(N_e)_{b a} = ⟨b, e|U|a⟩`. -/
def krausOf {A' B : Type*} (U : Matrix (B × E) A' ℂ) (e : E) : Matrix B A' ℂ :=
  Matrix.of fun b a => U (b, e) a

/-- **Generalized dephasing channel** with input and output identified (`A′ = B = ℂ^X`),
pp. 126–127 (PDF 135–136): some orthonormal basis `{|x⟩}` is transmitted without error,
`N(|x⟩⟨x|) = |x⟩⟨x|` for every `x`. -/
def IsGenDephasing (N : Superop X X) : Prop :=
  ∃ V ∈ Matrix.unitaryGroup X ℂ, ∀ x, N (basisProj V x) = basisProj V x

/-- The maximally entangled state `|Φ⟩_{AB} = k^{-1/2} ∑_{i=1}^k |i⟩_A|i⟩_B` on `Fin k × Fin k`
(p. 47, PDF 56). -/
def maxEntangledVec (k : ℕ) : Fin k × Fin k → ℂ :=
  fun ij => if ij.1 = ij.2 then ((Real.sqrt k)⁻¹ : ℂ) else 0

/-! ### Sanity checks -/

/-- In the computational basis complete dephasing keeps exactly the diagonal. -/
example (ρ : Matrix X X ℂ) (x y : X) :
    dephase (1 : Matrix X X ℂ) ρ x y = if x = y then ρ x x else 0 := by
  simp only [dephase, basisProj, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.sum_apply]
  by_cases h : x = y
  · subst h
    simp [Matrix.one_apply]
  · simp [Matrix.one_apply, h]

/-- The operator-sum matrices of a dephasing extension in the computational basis are
diagonal with entries `⟨e|φₓ⟩`. -/
example (φ : X → E → ℂ) (e : E) (b a : X) :
    krausOf (dephasingIso 1 1 φ) e b a = if b = a then φ a e else 0 := by
  simp [krausOf, dephasingIso, Matrix.one_apply]

end YardMAC.Degradable


