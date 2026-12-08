-- Prove2me | Definitions.hex_53.hex_61.Def_QCloneFan_Machines
-- name    : QCloneFan_Machines
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:42.937708+00:00
-- url     : https://prove2.me/theorems/536110d5-8656-572c-9a7a-7affebe0dbc7
-- title:
--   Explicit cloners of Sec. III: Bužek–Hillery (47)-(48), (72), unified T (96), (93), Fan et al. (64)-(65), mixed-state (119)-(121); Fock-to-qubit map of Sec. X.B
-- statement:
--   # Explicit cloning machines of Sec. III (pp. 18-29)
--
--   arXiv:1301.2956v4, Sec. III. Each machine is given by the output vectors it assigns to inputs
--   (all output registers in a fixed order; `|0⟩, |1⟩` the computational basis).
--
--   * `bhU0`, `bhU1`, `bhOut ψ` — the Bužek–Hillery cloner (47)-(48) on `1 ⊗ 2 ⊗ R` and its output on
--     `ψ = a|0⟩ + b|1⟩` (by linearity).
--   * `asymOut a b ψ` — the right-hand side of (72), `a|ψ⟩_A|Φ⁺⟩_{BR} + b|ψ⟩_B|Φ⁺⟩_{AR}`, registers
--     `(A, B), R`.
--   * `unifiedT c` — the operator (96) `αI + βP₁₂ + γP₁₃ + δP₂₃ + μP₁₂₃ + νP₁₃₂` on three qubits,
--     `c = (α, β, γ, δ, μ, ν)`; `P₁₂₃` moves qubit 1 to place 2, 2 to 3, 3 to 1.
--   * `place3 i ψ u` — the three-qubit vector with `ψ` at site `i` and the basis states `u` at the two
--     other sites (in increasing order), e.g. `place3 1 ψ ![0,1] = |0ψ1⟩`.
--   * `asym3Out α′ β′ γ′ ψ` — the `d = 2` output (93) on `A, B, C` and ancillas `R, S`.
--   * `fanOut d N k ψ` — the output of the Fan et al. machine (64)-(65) on `|ψ⟩^{⊗N}` expanded as in
--     (63), registers `M = N + k` qudits and ancilla `|R_j⟩` (orthonormal, indexed by the occupation
--     vectors `j` with `|j| = M − N`).
--   * `tildeState M n` — `|M−n, n~⟩` (p. 28): the components of `|M−n, n⟩` multiplied by
--     successive powers `ω⁰, ω¹, …` of `ω = exp(2πi (M−n)! n!/M!)`, the components taken in increasing
--     binary order (first qubit most significant), as in the example `|2,1~⟩`.
--   * `cloner119`, `mixCloner K` — the 2 → 3 cloner (119) and the 2 → M cloner (120)-(121),
--     `M = K + 2`, as linear maps from two qubits to `M` qubits ⊗ ancilla `R_k` (`k ≤ M − 2`), defined
--     on the basis `|2,0⟩, |1,1⟩, |0,2⟩, |1,1~⟩` (`|01⟩ = (|1,1⟩ + |1,1~⟩)/√2`,
--     `|10⟩ = (|1,1⟩ − |1,1~⟩)/√2`).
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III, Eqs. (47)-(48), (64)-(65), (72), (93), (96), (119)-(121), pp. 18-29; Sec. X.B, p. 80

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

/-!
# Explicit cloning machines of Sec. III (pp. 18-29)

arXiv:1301.2956v4, Sec. III. Each machine is given by the output vectors it assigns to inputs
(all output registers in a fixed order; `|0⟩, |1⟩` the computational basis).

* `bhU0`, `bhU1`, `bhOut ψ` — the Bužek–Hillery cloner (47)-(48) on `1 ⊗ 2 ⊗ R` and its output on
  `ψ = a|0⟩ + b|1⟩` (by linearity).
* `asymOut a b ψ` — the right-hand side of (72), `a|ψ⟩_A|Φ⁺⟩_{BR} + b|ψ⟩_B|Φ⁺⟩_{AR}`, registers
  `(A, B), R`.
* `unifiedT c` — the operator (96) `αI + βP₁₂ + γP₁₃ + δP₂₃ + μP₁₂₃ + νP₁₃₂` on three qubits,
  `c = (α, β, γ, δ, μ, ν)`; `P₁₂₃` moves qubit 1 to place 2, 2 to 3, 3 to 1.
* `place3 i ψ u` — the three-qubit vector with `ψ` at site `i` and the basis states `u` at the two
  other sites (in increasing order), e.g. `place3 1 ψ ![0,1] = |0ψ1⟩`.
* `asym3Out α′ β′ γ′ ψ` — the `d = 2` output (93) on `A, B, C` and ancillas `R, S`.
* `fanOut d N k ψ` — the output of the Fan et al. machine (64)-(65) on `|ψ⟩^{⊗N}` expanded as in
  (63), registers `M = N + k` qudits and ancilla `|R_j⟩` (orthonormal, indexed by the occupation
  vectors `j` with `|j| = M − N`).
* `tildeState M n` — `|M−n, n~⟩` (p. 28): the components of `|M−n, n⟩` multiplied by
  successive powers `ω⁰, ω¹, …` of `ω = exp(2πi (M−n)! n!/M!)`, the components taken in increasing
  binary order (first qubit most significant), as in the example `|2,1~⟩`.
* `cloner119`, `mixCloner K` — the 2 → 3 cloner (119) and the 2 → M cloner (120)-(121),
  `M = K + 2`, as linear maps from two qubits to `M` qubits ⊗ ancilla `R_k` (`k ≤ M − 2`), defined
  on the basis `|2,0⟩, |1,1⟩, |0,2⟩, |1,1~⟩` (`|01⟩ = (|1,1⟩ + |1,1~⟩)/√2`,
  `|10⟩ = (|1,1⟩ − |1,1~⟩)/√2`).
-/

noncomputable section

namespace QCloneFan

open Matrix
open scoped ComplexConjugate Kronecker

/-- Eq. (47): `U|0⟩₁|0⟩₂|0⟩_R = √(2/3)|000⟩ + √(1/6)(|01⟩ + |10⟩)|1⟩_R`. -/
def bhU0 : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
  (if p.1.1 = 0 ∧ p.1.2 = 0 ∧ p.2 = 0 then (Real.sqrt (2 / 3) : ℂ) else 0) +
  (if p.1.1 ≠ p.1.2 ∧ p.2 = 1 then (Real.sqrt (1 / 6) : ℂ) else 0)

/-- Eq. (48): `U|1⟩₁|0⟩₂|0⟩_R = √(2/3)|111⟩ + √(1/6)(|01⟩ + |10⟩)|0⟩_R`. -/
def bhU1 : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
  (if p.1.1 = 1 ∧ p.1.2 = 1 ∧ p.2 = 1 then (Real.sqrt (2 / 3) : ℂ) else 0) +
  (if p.1.1 ≠ p.1.2 ∧ p.2 = 0 then (Real.sqrt (1 / 6) : ℂ) else 0)

/-- The Bužek–Hillery output on `ψ = a|0⟩ + b|1⟩` (linearity): `a U|000⟩ + b U|100⟩`. -/
def bhOut (ψ : Fin 2 → ℂ) : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p => ψ 0 * bhU0 p + ψ 1 * bhU1 p

/-- Right-hand side of (72): `a|ψ⟩_A|Φ⁺⟩_{BR} + b|ψ⟩_B|Φ⁺⟩_{AR}`, registers `((A, B), R)`. -/
def asymOut (a b : ℝ) (ψ : Fin 2 → ℂ) : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
  (a : ℂ) * ψ p.1.1 * bell 2 0 0 (p.1.2, p.2) + (b : ℂ) * ψ p.1.2 * bell 2 0 0 (p.1.1, p.2)

/-- Eq. (96): `T = αI + βP₁₂ + γP₁₃ + δP₂₃ + μP₁₂₃ + νP₁₃₂` on `(ℂ²)^{⊗3}`,
`c = (α, β, γ, δ, μ, ν)`. -/
def unifiedT (c : Fin 6 → ℝ) : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  (c 0 : ℂ) • (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) +
  (c 1 : ℂ) • MixedCloning.Optimal.permMatrix (a := Fin 2) 3 (Equiv.swap 0 1) +
  (c 2 : ℂ) • MixedCloning.Optimal.permMatrix (a := Fin 2) 3 (Equiv.swap 0 2) +
  (c 3 : ℂ) • MixedCloning.Optimal.permMatrix (a := Fin 2) 3 (Equiv.swap 1 2) +
  (c 4 : ℂ) • MixedCloning.Optimal.permMatrix (a := Fin 2) 3 (finRotate 3) +
  (c 5 : ℂ) • MixedCloning.Optimal.permMatrix (a := Fin 2) 3 (finRotate 3).symm

/-- The three-qubit vector with `ψ` at site `i` and `u` at the other two sites, in increasing
order (`Fin.succAbove i`). -/
def place3 (i : Fin 3) (ψ : Fin 2 → ℂ) (u : Fin 2 → Fin 2) : (Fin 3 → Fin 2) → ℂ :=
  fun w => ψ (w i) * if (fun t => w (i.succAbove t)) = u then 1 else 0

/-- Eq. (93) for `d = 2`: the output on `A, B, C` (sites `0, 1, 2`) and ancillas `(R, S)`:
`√(d/(2d+2))[α′|ψ⟩_A(|Φ⁺⟩_{BR}|Φ⁺⟩_{CS} + |Φ⁺⟩_{BS}|Φ⁺⟩_{CR}) + β′|ψ⟩_B(…) + γ′|ψ⟩_C(…)]`. -/
def asym3Out (α' β' γ' : ℝ) (ψ : Fin 2 → ℂ) : (Fin 3 → Fin 2) × (Fin 2 × Fin 2) → ℂ :=
  fun p =>
    let w := p.1
    let r := p.2.1
    let s := p.2.2
    let Φ := bell 2 0 0
    (Real.sqrt (2 / (2 * 2 + 2)) : ℂ) *
      ((α' : ℂ) * ψ (w 0) * (Φ (w 1, r) * Φ (w 2, s) + Φ (w 1, s) * Φ (w 2, r)) +
       (β' : ℂ) * ψ (w 1) * (Φ (w 0, r) * Φ (w 2, s) + Φ (w 0, s) * Φ (w 2, r)) +
       (γ' : ℂ) * ψ (w 2) * (Φ (w 0, r) * Φ (w 1, s) + Φ (w 0, s) * Φ (w 1, r)))

/-- Eq. (65): `α_{nj} = √((M−N)!(N+d−1)!/(M+d−1)!) √(∏_k (n_k+j_k)!/(n_k! j_k!))`, `M = N + k`. -/
def fanAlpha (d N k : ℕ) (n j : Fin d → ℕ) : ℝ :=
  Real.sqrt ((k.factorial * (N + d - 1).factorial : ℝ) / (N + k + d - 1).factorial) *
    Real.sqrt (∏ t, ((n t + j t).factorial : ℝ) / ((n t).factorial * (j t).factorial))

/-- Eqs. (63)-(65): the output of the Fan et al. cloner on `|ψ⟩^{⊗N} = Σ_n √(N!/∏n_i!) xⁿ |n⟩`,
`|n⟩|R⟩ ↦ Σ_j α_{nj} |n + j⟩|R_j⟩` (`|j| = M − N = k`, `|R_j⟩` orthonormal). -/
def fanOut (d N k : ℕ) (ψ : Fin d → ℂ) :
    (Fin (N + k) → Fin d) × ↥(Finset.Nat.antidiagonalTuple d k) → ℂ :=
  fun p => ∑ n ∈ Finset.Nat.antidiagonalTuple d N,
    (Real.sqrt (Nat.multinomial Finset.univ n) : ℂ) * (∏ t, ψ t ^ n t) *
      (fanAlpha d N k n p.2.1 : ℂ) * symState (N + k) (n + p.2.1) p.1

/-- Binary value of a qubit word, first qubit most significant. -/
def binVal {M : ℕ} (w : Fin M → Fin 2) : ℕ := ∑ t : Fin M, (w t : ℕ) * 2 ^ (M - 1 - (t : ℕ))

/-- Number of ones of a qubit word. -/
def ones {M : ℕ} (w : Fin M → Fin 2) : ℕ := (Finset.univ.filter fun t => w t = 1).card

/-- `|M−n, n~⟩` (p. 28): `C(M,n)^{-1/2} Σ_w ω^{r(w)} |w⟩` over the words `w` with `n` ones, `r(w)`
the position of `w` among them in increasing binary order, `ω = exp(2πi (M−n)! n!/M!)`. -/
def tildeState (M n : ℕ) : (Fin M → Fin 2) → ℂ :=
  fun w => if ones w = n then
    Complex.exp (2 * Real.pi * Complex.I / (Nat.choose M n : ℂ)) ^
        (Finset.univ.filter fun w' : Fin M → Fin 2 => ones w' = n ∧ binVal w' < binVal w).card *
      ((Real.sqrt (Nat.choose M n))⁻¹ : ℝ)
  else 0

/-- A linear map from two qubits, given by its values `v20, v11, v02, vT` on `|2,0⟩ = |00⟩`,
`|1,1⟩ = (|01⟩+|10⟩)/√2`, `|0,2⟩ = |11⟩`, `|1,1~⟩ = (|01⟩−|10⟩)/√2`, as a matrix with columns
indexed by `Fin 2 × Fin 2`. -/
def onSymBasis {κ : Type*} (v20 v11 v02 vT : κ → ℂ) : Matrix κ (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun x q =>
    if q = (0, 0) then v20 x
    else if q = (1, 1) then v02 x
    else if q = (0, 1) then (v11 x + vT x) / Real.sqrt 2
    else (v11 x - vT x) / Real.sqrt 2

/-- Eq. (119): the `2 → 3` mixed-state cloner (ancilla `R₀, R₁`):
`|2,0⟩ ↦ √(3/4)|3,0⟩R₀ + √(1/4)|2,1⟩R₁`, `|1,1⟩ ↦ √(1/2)|2,1⟩R₀ + √(1/2)|1,2⟩R₁`,
`|0,2⟩ ↦ √(1/4)|1,2⟩R₀ + √(3/4)|0,3⟩R₁`, `|1,1~⟩ ↦ √(1/2)|2,1~⟩R₀ + √(1/2)|1,2~⟩R₁`. -/
def cloner119 : Matrix ((Fin 3 → Fin 2) × Fin 2) (Fin 2 × Fin 2) ℂ :=
  onSymBasis
    (fun p => (if p.2 = 0 then (Real.sqrt (3 / 4) : ℂ) * dicke 3 0 p.1
      else (Real.sqrt (1 / 4) : ℂ) * dicke 3 1 p.1))
    (fun p => (if p.2 = 0 then (Real.sqrt (1 / 2) : ℂ) * dicke 3 1 p.1
      else (Real.sqrt (1 / 2) : ℂ) * dicke 3 2 p.1))
    (fun p => (if p.2 = 0 then (Real.sqrt (1 / 4) : ℂ) * dicke 3 2 p.1
      else (Real.sqrt (3 / 4) : ℂ) * dicke 3 3 p.1))
    (fun p => (if p.2 = 0 then (Real.sqrt (1 / 2) : ℂ) * tildeState 3 1 p.1
      else (Real.sqrt (1 / 2) : ℂ) * tildeState 3 2 p.1))

/-- Eq. (121): `α_{jk} = √(6(M−2)!(M−j−k)!(j+k)! / ((2−j)!(M+1)!(M−2−k)! j! k!))`, `M = K + 2`. -/
def mixAlpha (K j k : ℕ) : ℝ :=
  Real.sqrt ((6 * K.factorial * (K + 2 - j - k).factorial * (j + k).factorial : ℝ) /
    ((2 - j).factorial * (K + 3).factorial * (K - k).factorial * j.factorial * k.factorial))

/-- Eq. (120): the `2 → M` mixed-state cloner, `M = K + 2`, ancilla `R_k`, `k = 0, …, M − 2`:
`|2,0⟩ ↦ Σ_k α_{0k}|M−k, k⟩R_k`, `|1,1⟩ ↦ Σ_k α_{1k}|M−k−1, k+1⟩R_k`,
`|0,2⟩ ↦ Σ_k α_{2k}|M−k−2, k+2⟩R_k`, `|1,1~⟩ ↦ Σ_k α_{1k}|M−k−1, k+1~⟩R_k`. -/
def mixCloner (K : ℕ) : Matrix ((Fin (K + 2) → Fin 2) × Fin (K + 1)) (Fin 2 × Fin 2) ℂ :=
  onSymBasis
    (fun p => (mixAlpha K 0 p.2 : ℂ) * dicke (K + 2) p.2 p.1)
    (fun p => (mixAlpha K 1 p.2 : ℂ) * dicke (K + 2) (p.2 + 1) p.1)
    (fun p => (mixAlpha K 2 p.2 : ℂ) * dicke (K + 2) (p.2 + 2) p.1)
    (fun p => (mixAlpha K 1 p.2 : ℂ) * tildeState (K + 2) (p.2 + 1) p.1)

/-- Sec. X.B: the two-qubit-plus-ancilla vector of a Fock polynomial in the modes
`0 = a_H†, 1 = a_V†` (system) and `2, 3` (ancilla `H_a`, `V_a`), under `|2H⟩ ↦ |00⟩`,
`|H,V⟩ ↦ (|01⟩+|10⟩)/√2`, `|2V⟩ ↦ |11⟩`, `|H⟩_a ↦ |0⟩_R`, `|V⟩_a ↦ |1⟩_R`: the amplitude of the
normalized Fock state `|n_H, n_V⟩|r⟩_a` is `coeff · √(n_H! n_V!)`, divided by `√C(2, n_V)` for each
of its symmetric qubit components. -/
def fockToQubit (P : MvPolynomial (Fin 4) ℂ) : (Fin 2 × Fin 2) × Fin 2 → ℂ :=
  fun p =>
    let nV := (p.1.1 : ℕ) + (p.1.2 : ℕ)
    let nH := 2 - nV
    MvPolynomial.coeff (Finsupp.single (0 : Fin 4) nH + Finsupp.single (1 : Fin 4) nV +
        Finsupp.single (if p.2 = 0 then (2 : Fin 4) else 3) 1) P *
      (Real.sqrt ((nH.factorial * nV.factorial : ℕ) : ℝ) / Real.sqrt (Nat.choose 2 nV) : ℝ)

end QCloneFan


