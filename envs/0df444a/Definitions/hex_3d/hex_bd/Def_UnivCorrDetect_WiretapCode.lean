-- Prove2me | Definitions.hex_3d.hex_bd.Def_UnivCorrDetect_WiretapCode
-- name    : UnivCorrDetect_WiretapCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:59.926426+00:00
-- url     : https://prove2.me/theorems/3dbdb108-8f1e-5d37-9740-d5345a82ba86
-- title:
--   Definition 11 — shared-randomness-assisted cq wiretap code; decoding error and key-averaged leakage (Eqs. (71), (81)–(83))
-- statement:
--   A wiretap channel is $W:\mathcal X\to\mathcal D(\mathcal H_B\otimes\mathcal H_E)$, $x\mapsto\rho^x_{BE}$, with $\rho^x_B=\operatorname{Tr}_E\rho^x_{BE}$ and $\rho^x_E=\operatorname{Tr}_B\rho^x_{BE}$. A code for $n$ uses with $M$ messages and $K$ keys consists of the number $k$ of shared i.i.d. symbols (known to Alice, Bob and Eve), an encoder $f:[M]\times[K]\times\mathcal X^k\to\mathcal X^n$ (the key $\kappa$ is Alice's local uniform randomness), and Bob's POVM $\{\Lambda^s_m\}_m$ on $\mathcal H_B^{\otimes n}$ for each $s$. With shared randomness $S\sim p^{\otimes k}$:
--
--   * decoding error of $(m,\kappa)$: $1-\mathbb E_S\operatorname{Tr}[\Lambda^S_m\rho^{f(m,\kappa,S)}_{B^n}]$;
--   * leakage of $m$ (Eqs. (81), (83)): $\mathbb E_S\big\|\frac1K\sum_\kappa\rho^{f(m,\kappa,S)}_{E^n}-\rho_E^{\otimes n}\big\|_1$, where $\rho_E=\sum_xp(x)\rho^x_E$.
--
--   **Formalization Note.** Definition 11 prints the secrecy criterion for a fixed key, $\mathbb E_S\|\rho^{f(m,k,S)}_{E^n}-\rho_E^{\otimes n}\|_1$, and the reliability criterion with $f(m,s)$. The proof of Theorem 12 bounds the key-averaged state (Eq. (81)) and identifies it with the criterion in Eq. (83). The fixed-key quantity does not vanish in general (see Theorem 12), so the leakage here is the key-averaged one. Reliability is required for every key.
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Definition 11, p. 12; Eqs. (81)–(83), pp. 13–14

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic

/-!
# Shared-randomness-assisted cq wiretap codes (Definition 11)

arXiv:2609.29954v1, Definition 11 (p. 12), with the secrecy criterion of the proof of Theorem 12,
Eqs. (81)–(83) (pp. 13–14).

A wiretap channel is `W : X → D(H_B ⊗ H_E)`, `x ↦ ρ^x_{BE}`; Bob's and Eve's outputs are the
marginals `ρ^x_B = Tr_E ρ^x_{BE}`, `ρ^x_E = Tr_B ρ^x_{BE}`. The shared random variable `S` (known to
Alice, Bob and Eve) is a string of `k` i.i.d. samples of an unknown distribution `p` on `X`. Alice
encodes message `m ∈ [M]` with a local uniform key `κ ∈ [K]` by `f : [M] × [K] × X^k → X^n`; Bob
decodes `m` with the POVM `{Λ^s_m}_m`.

* Reliability (Eq. (71), first line, for every key): `1 − E_S Tr[Λ^S_m ρ_{B^n}^{f(m,κ,S)}]`.
* Secrecy (Eqs. (81), (83)): `E_S ‖(1/K) Σ_κ ρ_{E^n}^{f(m,κ,S)} − ρ_E^{⊗n}‖₁` with
  `ρ_E = Σ_x p(x) ρ^x_E`.
-/

namespace UnivCorrDetect

open Matrix

/-- A shared-randomness-assisted wiretap code for `n` channel uses with `M` messages and `K` keys
(Definition 11); the shared randomness is `k` i.i.d. symbols of `X`. -/
structure WiretapCode (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (n M K : ℕ) where
  /-- Number of i.i.d. shared symbols. -/
  k : ℕ
  /-- Encoder `f : [M] × [K] × X^k → X^n`. -/
  f : Fin M → Fin K → (Fin k → X) → (Fin n → X)
  /-- Bob's decoding POVM `{Λ^s_m}_m` for each value `s` of the shared randomness. -/
  Λ : (Fin k → X) → Fin M → Matrix (Fin n → B) (Fin n → B) ℂ
  /-- Each `{Λ^s_m}_m` is a POVM. -/
  povm : ∀ s, IsPOVM (Λ s)

variable {X B E : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] {n M K : ℕ}

/-- Bob's decoding error for message `m` sent with key `κ`:
`1 − Σ_s p^{⊗k}(s) Tr[Λ^s_m ρ_{B^n}^{f(m,κ,s)}]`. -/
noncomputable def WiretapCode.decError (code : WiretapCode X B n M K) (p : X → ℝ)
    (W : X → Matrix (B × E) (B × E) ℂ) (m : Fin M) (κ : Fin K) : ℝ :=
  1 - ∑ s : Fin code.k → X, iidProb p s *
    (code.Λ s m * tensorProd (fun i => QAlgorithms.traceRight (W (code.f m κ s i)))).trace.re

/-- The key-averaged leakage of message `m` (Eqs. (81), (83)):
`Σ_s p^{⊗k}(s) ‖(1/K) Σ_κ ρ_{E^n}^{f(m,κ,s)} − ρ_E^{⊗n}‖₁`, `ρ_E = Σ_x p(x) Tr_B ρ^x_{BE}`. -/
noncomputable def WiretapCode.leakage (code : WiretapCode X B n M K) (p : X → ℝ)
    (W : X → Matrix (B × E) (B × E) ℂ) (m : Fin M) : ℝ :=
  ∑ s : Fin code.k → X, iidProb p s *
    traceNorm ((1 / (K : ℂ)) • ∑ κ : Fin K,
        tensorProd (fun i => QAlgorithms.traceLeft (W (code.f m κ s i)))
      - tensorPow (∑ x, (p x : ℂ) • QAlgorithms.traceLeft (W x)) n)

end UnivCorrDetect


