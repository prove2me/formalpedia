-- Prove2me | Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal
-- name    : NoisyStorageOT_TwoUniversal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:16.199143+00:00
-- url     : https://prove2.me/theorems/6dd101fc-9c3e-5ebe-8091-bcf4dc141fe6
-- title:
--   Two-universal classes, the zero-padded restriction $x|_I$ and the hashed states $d(F(X)|F,\rho_E)$, $d(F(X)|F,D,\rho_E)$
-- statement:
--   Bit strings $\{0,1\}^n$ are functions $\mathrm{Fin}\,n\to\mathrm{Bool}$, with false read as 0.
--
--   1. **Two-universal class (p. 3).** A class is a nonempty finite set $\mathcal F$ of functions $f:\{0,1\}^n\to\{0,1\}^\ell$. It is two-universal if, for all $x\ne y$ and $f$ uniform on $\mathcal F$, $\Pr[f(x)=f(y)]\le2^{-\ell}$.
--   2. **Padded restriction (p. 3 and footnote [40]).** $x|_I$ is the string of the bits $x_i$, $i\in I$, in increasing order of $i$, padded with $0$'s to $n$ bits: position $j<|I|$ holds the bit at the $j$-th smallest element of $I$, and positions $j\ge|I|$ hold $0$.
--   3. **Hashed states (Lemma 1).** Let $F$ be uniform on $\mathcal F$ and independent of a cq-state $\rho_{XE}$ with $X\in\{0,1\}^n$. The cq-state of $F(X)$ against the classical register $F$ and $E$ gives $d(F(X)|F,\rho_E)$. With an additional classical register $D$ (a ccq-state $\rho_{XDE}$ given by blocks $\rho_{x,\delta}$), the cq-state of $F(X)$ against $(F,D,E)$ gives $d(F(X)|F,D,\rho_E)$.
--
--   **Formalization Note.** "Uniformly at random from $\mathcal F$" is the uniform distribution on the elements of the finite set $\mathcal F$.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. I, p. 3, and footnote [40], p. 8

import Mathlib
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ

/-!
# Two-universal hashing, the padded restriction `x|_I` and the hashed cq-states of Lemma 1

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

* p. 3: "A class `𝓕` of functions `f : {0,1}^n → {0,1}^ℓ` is called two-universal if for all
  `x ≠ y ∈ {0,1}^n` and `f ∈ 𝓕` chosen uniformly at random from `𝓕`, we have
  `Pr[f(x) = f(y)] ≤ 2^{−ℓ}`."
* p. 3: "`x|_T` [denotes] the string `x = x_1, …, x_n` restricted to the bits indexed by the set
  `T ⊆ {1, …, n}`"; footnote [40], p. 8: "If `X|_{I_b}` is less than `n` bits long Alice pads the
  string `X|_{I_b}` with 0's to get an `n` bit-string in order to apply the hash function to `n`
  bits."
* Lemma 1, p. 3: `d(F(X)|F, ρ_E)` and `d(F(X)|F, D, ρ_E)` for `F` uniform on `𝓕` and independent
  of the cq-state (or ccq-state with the classical register `D`).

Bit strings `{0,1}^n` are `Fin n → Bool` (`false` = 0). A class is a finite set of functions, and
"uniformly at random from `𝓕`" is the uniform distribution on its elements.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

/-- Hash functions `{0,1}^n → {0,1}^ℓ`. -/
abbrev Hash (n ℓ : ℕ) : Type := (Fin n → Bool) → (Fin ℓ → Bool)

/-- Equality of hash functions is decidable (finite domain). -/
instance (n ℓ : ℕ) : DecidableEq (Hash n ℓ) := Fintype.decidablePiFintype

/-- **Two-universal class (p. 3).** A nonempty finite class `𝓕` of functions
`{0,1}^n → {0,1}^ℓ` such that for all `x ≠ y`, `Pr_{f ∈_R 𝓕}[f(x) = f(y)] ≤ 2^{−ℓ}`. -/
def IsTwoUniversal {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) : Prop :=
  𝓕.Nonempty ∧ ∀ x y : Fin n → Bool, x ≠ y →
    ((𝓕.filter (fun f => f x = f y)).card : ℝ) / (𝓕.card : ℝ) ≤ 1 / 2 ^ ℓ

/-- **The padded restriction (p. 3 and footnote [40]).** The string `x|_I` (the bits `x_i`,
`i ∈ I`, in increasing order of `i`) padded with `0`s to `n` bits: position `j < |I|` holds
the bit of `x` at the `j`-th smallest element of `I`, positions `j ≥ |I|` hold `0`. -/
def restrictPad {n : ℕ} (x : Fin n → Bool) (I : Finset (Fin n)) : Fin n → Bool :=
  fun j => if h : (j : ℕ) < I.card then x (I.orderEmbOfFin rfl ⟨j, h⟩) else false

/-- The cq-state of `F(X)` against `(F, ρ_E)` (first display of Lemma 1): `F` uniform on `𝓕`,
independent of the cq-state with blocks `σ x = P_X(x) ρ^x_E`. The adversary holds the classical
register `F` and `E`. -/
noncomputable def hashedState {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) {E : Type}
    (σ : (Fin n → Bool) → Matrix E E ℂ) : (Fin ℓ → Bool) → Matrix (↥𝓕 × E) (↥𝓕 × E) ℂ :=
  cqOfEnsemble (Ω := ↥𝓕 × (Fin n → Bool)) (fun _ => 1 / (𝓕.card : ℝ))
    (fun ω => (ω.1 : Hash n ℓ) ω.2) (fun ω => ω.1) (fun ω => σ ω.2)

/-- The cq-state of `F(X)` against `(F, D, ρ_E)` (Eq. (3) of Lemma 1): a ccq-state with blocks
`ρ x δ = P_{XD}(x, δ) ρ^{x,δ}_E` for the secret `X` and an additional classical register `D`,
and `F` uniform on `𝓕` and independent of it. The adversary holds `F`, `D` and `E`. -/
noncomputable def hashedStateSide {n ℓ : ℕ} (𝓕 : Finset (Hash n ℓ)) {𝒟 E : Type}
    [Fintype 𝒟] [DecidableEq 𝒟] (ρ : (Fin n → Bool) → 𝒟 → Matrix E E ℂ) :
    (Fin ℓ → Bool) → Matrix ((↥𝓕 × 𝒟) × E) ((↥𝓕 × 𝒟) × E) ℂ :=
  cqOfEnsemble (Ω := ↥𝓕 × (Fin n → Bool) × 𝒟) (fun _ => 1 / (𝓕.card : ℝ))
    (fun ω => (ω.1 : Hash n ℓ) ω.2.1) (fun ω => (ω.1, ω.2.2)) (fun ω => ρ ω.2.1 ω.2.2)

end NoisyStorageOT


