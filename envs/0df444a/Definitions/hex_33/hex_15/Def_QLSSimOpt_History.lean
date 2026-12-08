-- Prove2me | Definitions.hex_33.hex_15.Def_QLSSimOpt_History
-- name    : QLSSimOpt_History
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:15.098251+00:00
-- url     : https://prove2.me/theorems/3315047d-9289-5eef-8a2c-d6911efdebf3
-- title:
--   The cyclic parity-history family (Definition 6.2), the set 𝒯, parity, and the bit oracle (pp. 25–26)
-- statement:
--   Definition 6.2 (p. 25) for real $\kappa\ge4$, $m\ge1$, $z\in\{0,1\}^m$ (`z : Fin m → Bool`): $\lambda=(\kappa-1)/(\kappa+1)$, $\ell=\lceil8\kappa\rceil$, $L=2\ell+2m$; clock $K\simeq\mathbb C^L$ and work qubit $W$; the gate sequence (43) $I^{\ell-1},X^{z_1},\dots,X^{z_m},I^{\ell},X^{z_m},\dots,X^{z_1},I$ as flip bits (`histFlip`); $B_z=\sum_j|j+1\bmod L\rangle\langle j|\otimes V_j$, $H_z=(I-\lambda B_z)/(1+\lambda)$, $|b_{\rm hist}\rangle=\ell^{-1/2}\sum_{i<\ell}|i\rangle_K|0\rangle_W$ (44). `histT ℓ m j` is $j\in\mathcal T=\{\ell+m-1,\dots,2\ell+m-2\}$ (Lemma 6.3). `parity z` $=z_1\oplus\dots\oplus z_m$. The bit oracle $|i\rangle|c\rangle\mapsto|i\rangle|c\oplus z_i\rangle$ (p. 26) on $\lceil\log_2 m\rceil+1$ qubits (identity on unused index strings); `BitAlg m` are query algorithms over this one oracle whose output is the leaf flag; `BitCircuit` the measurement-free circuits over it.
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Definition 6.2 and the bit oracle, p. 25-26

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel

/-!
# The cyclic parity-history family and the bit oracle

Gao, Ji and Liu, arXiv:2609.33686v1, Definition 6.2 ((42)–(44), p. 25), the set `𝒯` of Lemma 6.3
(p. 26), and the bit oracle `|i⟩|c⟩ ↦ |i⟩|c ⊕ z_i⟩` (p. 26).

The clock register `K ≃ ℂ^L` has basis `Fin L`; the work qubit `W` has basis `Bool`; `K ⊗ W` is
indexed by `Fin L × Bool`. The hidden string `z = (z₁, …, z_m) ∈ {0,1}^m` is `z : Fin m → Bool`
(`z_{i+1}` is `z i`). The transition gate `V_j` is `X^{f_j}` with the flip bit `f_j` read off (43).
-/

set_option autoImplicit false

namespace QLSSimOpt

open QAlgorithms Matrix

/-- (42): `λ = (κ − 1)/(κ + 1)`. -/
noncomputable def histLambda (κ : ℝ) : ℝ := (κ - 1) / (κ + 1)

/-- (42): `ℓ = ⌈8κ⌉`. -/
noncomputable def histEll (κ : ℝ) : ℕ := ⌈8 * κ⌉₊

/-- (42): `L = 2ℓ + 2m`. -/
noncomputable def histL (κ : ℝ) (m : ℕ) : ℕ := 2 * histEll κ + 2 * m

/-- (43): the flip bit of the transition gate `V_j` (`V_j = X^{f_j}`), for the sequence
`I^{ℓ−1}, X^{z₁}, …, X^{z_m}, I^{ℓ}, X^{z_m}, …, X^{z₁}, I` (indices `j = 0, …, L − 1`). -/
def histFlip (ℓ m : ℕ) (z : Fin m → Bool) (j : ℕ) : Bool :=
  if h : ℓ - 1 ≤ j ∧ j < ℓ - 1 + m then z ⟨j - (ℓ - 1), by omega⟩
  else if h' : 2 * ℓ - 1 + m ≤ j ∧ j < 2 * ℓ - 1 + 2 * m then
    z ⟨m - 1 - (j - (2 * ℓ - 1 + m)), by omega⟩
  else false

/-- (44): `B_z = Σ_{j=0}^{L−1} |j + 1 mod L⟩⟨j| ⊗ V_j` on `K ⊗ W`. -/
noncomputable def histB (κ : ℝ) (m : ℕ) (z : Fin m → Bool) :
    Matrix (Fin (histL κ m) × Bool) (Fin (histL κ m) × Bool) ℂ :=
  Matrix.of fun p q =>
    if (p.1 : ℕ) = ((q.1 : ℕ) + 1) % histL κ m ∧ p.2 = xor q.2 (histFlip (histEll κ) m z q.1)
    then 1 else 0

/-- (44): `H_z = (I − λ B_z)/(1 + λ)`. -/
noncomputable def histH (κ : ℝ) (m : ℕ) (z : Fin m → Bool) :
    Matrix (Fin (histL κ m) × Bool) (Fin (histL κ m) × Bool) ℂ :=
  (((1 + histLambda κ)⁻¹ : ℝ) : ℂ) • (1 - ((histLambda κ : ℝ) : ℂ) • histB κ m z)

/-- (44): `|b_hist⟩ = ℓ^{−1/2} Σ_{i=0}^{ℓ−1} |i⟩_K |0⟩_W`. -/
noncomputable def histBvec (κ : ℝ) (m : ℕ) : EuclideanSpace ℂ (Fin (histL κ m) × Bool) :=
  WithLp.toLp 2 fun p =>
    if (p.1 : ℕ) < histEll κ ∧ p.2 = false then ((Real.sqrt (histEll κ))⁻¹ : ℝ) else 0

/-- Lemma 6.3 (p. 26): `𝒯 = {ℓ + m − 1, …, 2ℓ + m − 2}`. -/
abbrev histT (ℓ m : ℕ) (j : ℕ) : Prop := ℓ + m - 1 ≤ j ∧ j ≤ 2 * ℓ + m - 2

/-- The parity `z₁ ⊕ ⋯ ⊕ z_m`. -/
def parity {m : ℕ} (z : Fin m → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => z i = true).card % 2 = 1)

/-- The bit-flip map of the bit oracle on `⌈log₂ m⌉ + 1` qubits (index wires first, then the target
wire `c`): `|i⟩|c⟩ ↦ |i⟩|c ⊕ z_i⟩` for `i < m`; identity on unused index strings `i ≥ m`. -/
def bitFlipMap (m : ℕ) (z : Fin m → Bool) (x : Qubits (Nat.clog 2 m + 1)) :
    Qubits (Nat.clog 2 m + 1) :=
  if h : bitsToNat (fun j : Fin (Nat.clog 2 m) => x (Fin.castSucc j)) < m then
    Function.update x (Fin.last _) (xor (x (Fin.last _)) (z ⟨_, h⟩))
  else x

/-- p. 26: the bit oracle `O_z : |i⟩|c⟩ ↦ |i⟩|c ⊕ z_i⟩` (a permutation matrix). -/
def bitOracle (m : ℕ) (z : Fin m → Bool) :
    Matrix (Qubits (Nat.clog 2 m + 1)) (Qubits (Nat.clog 2 m + 1)) ℂ :=
  Matrix.of fun x x' => if x = bitFlipMap m z x' then 1 else 0

/-- Algorithms with query access to `z ∈ {0,1}^m` through the bit oracle (one oracle, `Ω = Unit`)
and a one-bit output (the flag of the leaf). -/
abbrev BitAlg (m : ℕ) := QueryAlg Unit (fun _ => Nat.clog 2 m + 1) 0

/-- Oracle circuits over the bit oracle on `N` wires. -/
abbrev BitCircuit (m N : ℕ) := OracleCircuit Unit (fun _ => Nat.clog 2 m + 1) N

/-- The oracle family of a bit algorithm. -/
def bitOrc (m : ℕ) (z : Fin m → Bool) :
    (o : Unit) → Matrix (Qubits ((fun _ => Nat.clog 2 m + 1) o))
      (Qubits ((fun _ => Nat.clog 2 m + 1) o)) ℂ :=
  fun _ => bitOracle m z

example : histFlip 3 2 (fun _ => true) 2 = true := by decide

example : histFlip 3 2 (fun _ => true) 0 = false := by decide

end QLSSimOpt


