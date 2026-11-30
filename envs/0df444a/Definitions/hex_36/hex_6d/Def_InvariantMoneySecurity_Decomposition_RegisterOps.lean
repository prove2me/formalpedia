-- Prove2me | Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
-- name    : InvariantMoneySecurity_Decomposition_RegisterOps
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:29:06.254621+00:00
-- url     : https://prove2.me/theorems/366dd868-2664-52ce-aa5f-cfc37becd4ba
-- title:
--   Register tensor product and partial trace
-- statement:
--   Register operations on qubit registers of width $a+b$, used to state the two-register security game of invariant quantum money.
--
--   For a basis string $X\in\{0,1\}^{a+b}$ write $X=(X_L,X_R)$ with $X_L\in\{0,1\}^a$ its first $a$ bits and $X_R\in\{0,1\}^b$ its last $b$ bits (the little-endian convention of `appendBits`).
--
--   1. **Tensor product.** For operators $\sigma$ on $a$ qubits and $\tau$ on $b$ qubits,
--   $$(\sigma\otimes\tau)_{X,Y}=\sigma_{X_L,Y_L}\,\tau_{X_R,Y_R}.$$
--   2. **Partial trace over the second register.** For an operator $\rho$ on $a+b$ qubits,
--   $$(\operatorname{Tr}_2\rho)_{x,y}=\sum_{z\in\{0,1\}^b}\rho_{(x,z),(y,z)},$$
--   with no renormalization.
--
--   These are the standard constructions relating the joint two-register output of a forger to its two marginal states (Schmiedel–Yu, Definition 2.4 and the proof of Theorem 6.5).
--
--   **Formalization Note** `kronSplit σ τ` is the tensor product and `firstMarginal ρ` the partial trace over the last `b` qubits; `leftBits` and `rightBits` select the two halves.
-- source:
--   Schmiedel and Yu, Anchoring the Security of Invariant Quantum Money, STOC 2027 submission #164, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/164.pdf, Definition 2.4 (p. 9) and proof of Theorem 6.5 (p. 28)

import Definitions.hex_5e.hex_60.Def_InvariantMoneySecurity_Decomposition_SecurityAssumptions
set_option autoImplicit false
noncomputable section

namespace InvariantMoneySecurity.Decomposition

/-- The first `a` qubits of a register of width `a + b` (little-endian, as in `appendBits`). -/
def leftBits {a b : ℕ} (x : Bits (a + b)) : Bits a := fun j => x (Fin.castAdd b j)

/-- The last `b` qubits of a register of width `a + b`. -/
def rightBits {a b : ℕ} (x : Bits (a + b)) : Bits b := fun j => x (Fin.natAdd a j)

/-- Tensor product `σ ⊗ τ` of operators on the two halves of a register of width `a + b`. -/
def kronSplit {a b : ℕ} (σ : Matrix (Bits a) (Bits a) ℂ) (τ : Matrix (Bits b) (Bits b) ℂ) :
    Matrix (Bits (a + b)) (Bits (a + b)) ℂ :=
  fun X Y => σ (leftBits X) (leftBits Y) * τ (rightBits X) (rightBits Y)

/-- Partial trace over the last `b` qubits, with no renormalization. -/
def firstMarginal {a b : ℕ} (ρ : Matrix (Bits (a + b)) (Bits (a + b)) ℂ) :
    Matrix (Bits a) (Bits a) ℂ :=
  fun x y => ∑ z : Bits b, ρ (appendBits x z) (appendBits y z)

end InvariantMoneySecurity.Decomposition


