-- Prove2me | Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
-- name    : LyuNegativity_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:54:30.743325+00:00
-- url     : https://prove2.me/theorems/20af571a-d556-5f30-91b2-a1ef19c2b848
-- title:
--   Negativity, partial transpose, reduced states, and the matrix $M$ (Lyu 2026)
-- statement:
--   Definitions for Lyu (2026). A pure state of three parties is a vector $\psi$ on $\mathbb{C}^{d_A}\otimes\mathbb{C}^{d_B}\otimes\mathbb{C}^{d_C}$.
--
--   1. **Negativity** $N(H)$ of a Hermitian matrix: the sum of the absolute values of its negative eigenvalues (with multiplicity); $0$ for non-Hermitian input (never used).
--   2. **Partial transpose on $A$**: $\langle i,k|X^{T_A}|j,l\rangle=\langle j,k|X|i,l\rangle$.
--   3. **Reduced states** $\rho_{AB}=\mathrm{Tr}_C|\psi\rangle\langle\psi|$, $\rho_{AC}=\mathrm{Tr}_B|\psi\rangle\langle\psi|$, and the pure state $|\psi\rangle\langle\psi|$ across $A|BC$ (unnormalized; normalization is a hypothesis where needed).
--   4. **Blocks** $P_{ij}=(\langle i|\otimes I)P(|j\rangle\otimes I)$, **$Z_{ij}=p\,P_{ij}\otimes I+q\,I\otimes Q_{ij}$**, and the real matrix **$M$** with $M_{ii}=\langle w_i|Z_{ii}|w_i\rangle$, $M_{ij}=\tfrac12+\mathrm{Re}\langle w_j|Z_{ij}|w_i\rangle$ ($i\neq j$).
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 pp. 1-2 (definitions of negativity, partial transpose, witness form)

import Mathlib

/-!
# Definitions for Lyu (2026), "Quantum Negativity Is Monogamous" (arXiv:2611.40361)

States are vectors `ψ : a × (b × c) → ℂ` on `ℂ^{d_A} ⊗ ℂ^{d_B} ⊗ ℂ^{d_C}` (finite index types
`a`, `b`, `c`); operators are complex matrices indexed by products of these types.
-/

open Matrix
open scoped Kronecker

namespace LyuNegativity

variable {a b c : Type*}

/-- Negativity of a Hermitian matrix `H`: the sum of the absolute values of its negative
eigenvalues (defined as `0` if `H` is not Hermitian, a case that never occurs below).
For `H = ρ^{T_A}` with `Tr H = 1` this equals `(‖ρ^{T_A}‖₁ − 1)/2`. -/
noncomputable def negativity {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) : ℝ :=
  if h : H.IsHermitian then ∑ k, max 0 (-(h.eigenvalues k)) else 0

/-- Partial transpose on the first factor: `⟨i,k|X^{T_A}|j,l⟩ = ⟨j,k|X|i,l⟩`. -/
def ptA {m : Type*} (X : Matrix (a × m) (a × m) ℂ) : Matrix (a × m) (a × m) ℂ :=
  fun ix jy => X (jy.1, ix.2) (ix.1, jy.2)

/-- Reduced state `ρ_AB = Tr_C |ψ⟩⟨ψ|` of a vector `ψ` on `A ⊗ (B ⊗ C)`. -/
def rhoAB [Fintype c] (ψ : a × (b × c) → ℂ) : Matrix (a × b) (a × b) ℂ :=
  fun ix jy => ∑ z, ψ (ix.1, (ix.2, z)) * star (ψ (jy.1, (jy.2, z)))

/-- Reduced state `ρ_AC = Tr_B |ψ⟩⟨ψ|`. -/
def rhoAC [Fintype b] (ψ : a × (b × c) → ℂ) : Matrix (a × c) (a × c) ℂ :=
  fun iz ju => ∑ x, ψ (iz.1, (x, iz.2)) * star (ψ (ju.1, (x, ju.2)))

/-- The pure state `|ψ⟩⟨ψ|` on `A ⊗ (B ⊗ C)`, viewed across the cut `A | BC`. -/
def pureState (ψ : a × (b × c) → ℂ) : Matrix (a × (b × c)) (a × (b × c)) ℂ :=
  fun iv ju => ψ iv * star (ψ ju)

/-- The block `P_ij = (⟨i|_A ⊗ I_B) P (|j⟩_A ⊗ I_B)` of an operator `P` on `A ⊗ B`. -/
def blk (P : Matrix (a × b) (a × b) ℂ) (i j : a) : Matrix b b ℂ := fun x y => P (i, x) (j, y)

/-- `Z_ij = p P_ij ⊗ I_C + q I_B ⊗ Q_ij`, an operator on `B ⊗ C`. -/
def Zop [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ) (p q : ℝ) (i j : a) :
    Matrix (b × c) (b × c) ℂ :=
  (p : ℂ) • (blk P i j ⊗ₖ (1 : Matrix c c ℂ)) + (q : ℂ) • ((1 : Matrix b b ℂ) ⊗ₖ blk Q i j)

/-- The real matrix `M` of the paper: `M_ii = ⟨w_i|Z_ii|w_i⟩`,
`M_ij = 1/2 + Re⟨w_j|Z_ij|w_i⟩` for `i ≠ j`. -/
noncomputable def Mmat [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (P : Matrix (a × b) (a × b) ℂ) (Q : Matrix (a × c) (a × c) ℂ) (p q : ℝ)
    (w : a → (b × c → ℂ)) (i j : a) : ℝ :=
  if i = j then (star (w i) ⬝ᵥ (Zop P Q p q i i *ᵥ w i)).re
  else 1 / 2 + (star (w j) ⬝ᵥ (Zop P Q p q i j *ᵥ w i)).re

end LyuNegativity


