-- Prove2me | Definitions.hex_1a.hex_83.Def_QCloneFan_PhaseCovariant
-- name    : QCloneFan_PhaseCovariant
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:15.706335+00:00
-- url     : https://prove2.me/theorems/1a83afca-18bc-5f63-a443-c8aff5c89733
-- title:
--   The general 1 → M cloner for equatorial qubits (181)-(185), the value (188), the cloners (189)-(190), the ansatz (175), the economic machines (206)
-- statement:
--   # The general `1 → M` cloner for equatorial qubits (Sec. V.E, Eqs. (180)-(190), pp. 44-45)
--
--   arXiv:1301.2956v4, Sec. V.E. The most general cloner (181) with `N = 1` and output in the
--   symmetric subspace:
--   `|j⟩ ⊗ R ↦ Σ_{k=0}^{M} |(M−k)↑, k↓⟩ ⊗ |R_{jk}⟩` (`j = 0` is `|↑⟩ = |0⟩`, `j = 1` is `|↓⟩ = |1⟩`),
--   with unnormalized ancilla vectors `|R_{jk}⟩` in a finite ancilla space `ℂ^E` subject to the
--   unitarity condition (182) `Σ_k ⟨R_{j′k}|R_{jk}⟩ = δ_{jj′}`.
--
--   * `pcFeasible M R` — condition (182).
--   * `pcOut M R φ` — the output (183) on the equatorial qubit `(|↑⟩ + e^{iφ}|↓⟩)/√2`.
--   * `pcFidelity M R φ i` — `⟨Ψ|ρ_i|Ψ⟩` for the reduced state `ρ_i` of output qubit `i` (ancilla
--     and the other `M − 1` qubits traced out), Eq. (185).
--   * `pcOptimal M` — the value (188).
--   * `machine188 M` — the cloners (189) (`M = 2L`, ancilla `R₀, R₁`) and (190) (`M = 2L + 1`, no
--     ancilla; the ancilla space `ℂ²` is then left in `R₀`).
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.E, Eqs. (175)-(190), pp. 43-45; Sec. V.H, Eq. (206), p. 47

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

/-!
# The general `1 → M` cloner for equatorial qubits (Sec. V.E, Eqs. (180)-(190), pp. 44-45)

arXiv:1301.2956v4, Sec. V.E. The most general cloner (181) with `N = 1` and output in the
symmetric subspace:
`|j⟩ ⊗ R ↦ Σ_{k=0}^{M} |(M−k)↑, k↓⟩ ⊗ |R_{jk}⟩` (`j = 0` is `|↑⟩ = |0⟩`, `j = 1` is `|↓⟩ = |1⟩`),
with unnormalized ancilla vectors `|R_{jk}⟩` in a finite ancilla space `ℂ^E` subject to the
unitarity condition (182) `Σ_k ⟨R_{j′k}|R_{jk}⟩ = δ_{jj′}`.

* `pcFeasible M R` — condition (182).
* `pcOut M R φ` — the output (183) on the equatorial qubit `(|↑⟩ + e^{iφ}|↓⟩)/√2`.
* `pcFidelity M R φ i` — `⟨Ψ|ρ_i|Ψ⟩` for the reduced state `ρ_i` of output qubit `i` (ancilla
  and the other `M − 1` qubits traced out), Eq. (185).
* `pcOptimal M` — the value (188).
* `machine188 M` — the cloners (189) (`M = 2L`, ancilla `R₀, R₁`) and (190) (`M = 2L + 1`, no
  ancilla; the ancilla space `ℂ²` is then left in `R₀`).
-/

noncomputable section

namespace QCloneFan

open Matrix

/-- Eq. (182): `Σ_k ⟨R_{j′k}|R_{jk}⟩ = δ_{jj′}`. -/
def pcFeasible {E : Type*} [Fintype E] (M : ℕ) (R : Fin 2 → Fin (M + 1) → E → ℂ) : Prop :=
  ∀ j j' : Fin 2, ∑ k, braket (R j' k) (R j k) = if j = j' then 1 else 0

/-- Eq. (183) for `N = 1` and the equatorial input `(|↑⟩ + e^{iφ}|↓⟩)/√2`:
`Σ_j Ψ_j Σ_k |(M−k)↑, k↓⟩ ⊗ |R_{jk}⟩`. -/
def pcOut {E : Type*} (M : ℕ) (R : Fin 2 → Fin (M + 1) → E → ℂ) (φ : ℝ) :
    (Fin M → Fin 2) × E → ℂ :=
  fun p => ∑ j : Fin 2, ∑ k : Fin (M + 1), equator φ j * dicke M k p.1 * R j k p.2

/-- Eq. (185): the fidelity `⟨Ψ|ρ_i|Ψ⟩` of output qubit `i` with the equatorial input `Ψ`. -/
def pcFidelity {E : Type*} [Fintype E] (M : ℕ) (R : Fin 2 → Fin (M + 1) → E → ℂ) (φ : ℝ)
    (i : Fin M) : ℝ :=
  (expect (siteReduce i (QAlgorithms.traceRight (ketbra (pcOut M R φ) (pcOut M R φ))))
    (equator φ)).re

/-- Eq. (188): `1/2 + √(M(M+2))/(4M)` for even `M`, `1/2 + (M+1)/(4M)` for odd `M`. -/
def pcOptimal (M : ℕ) : ℝ :=
  if Even M then 1 / 2 + Real.sqrt ((M : ℝ) * (M + 2)) / (4 * M)
  else 1 / 2 + ((M : ℝ) + 1) / (4 * M)

/-- Eqs. (189)-(190) as ancilla data on `ℂ²` (`R₀ = |0⟩`, `R₁ = |1⟩`):
for `M = 2L`, `|↑⟩ ↦ (√2/2)(|(L+1)↑,(L−1)↓⟩R₀ + |L↑,L↓⟩R₁)`,
`|↓⟩ ↦ (√2/2)(|L↑,L↓⟩R₀ + |(L−1)↑,(L+1)↓⟩R₁)`;
for `M = 2L+1`, `|↑⟩ ↦ |(L+1)↑, L↓⟩`, `|↓⟩ ↦ |L↑, (L+1)↓⟩` (ancilla left in `R₀`). -/
def machine188 (M : ℕ) : Fin 2 → Fin (M + 1) → Fin 2 → ℂ :=
  fun j k e =>
    if Even M then
      (Real.sqrt 2 / 2 : ℂ) *
        (if j = 0 then
          ((if (k : ℕ) + 1 = M / 2 ∧ e = 0 then 1 else 0) + (if (k : ℕ) = M / 2 ∧ e = 1 then 1 else 0))
        else
          ((if (k : ℕ) = M / 2 ∧ e = 0 then 1 else 0) + (if (k : ℕ) = M / 2 + 1 ∧ e = 1 then 1 else 0)))
    else
      if j = 0 then (if (k : ℕ) = M / 2 ∧ e = 0 then 1 else 0)
      else (if (k : ℕ) = M / 2 + 1 ∧ e = 0 then 1 else 0)

/-- Eq. (177): `η(1, M) = Σ_{j=0}^{M−1} α_j α_{M−1−j} C(M−1, j)/√(C(M,j) C(M,j+1))`. -/
def etaPC (M : ℕ) (α : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, α j * α (Fin.rev j) * (Nat.choose (M - 1) j : ℝ) /
    Real.sqrt ((Nat.choose M j : ℝ) * Nat.choose M (j + 1))

/-- Eq. (175) on the equatorial qubit `Ψ = (|↑⟩ + e^{iφ}|↓⟩)/√2`, ancilla `R_j` orthonormal
(`j = 0, …, M−1`): `U|↑⟩R = Σ_j α_j |(M−j)↑, j↓⟩R_j`,
`U|↓⟩R = Σ_j α_{M−1−j} |(M−1−j)↑, (j+1)↓⟩R_j`. -/
def ansatzOut (M : ℕ) (α : Fin M → ℝ) (φ : ℝ) : (Fin M → Fin 2) × Fin M → ℂ :=
  fun p => equator φ 0 * (α p.2 : ℂ) * dicke M p.2 p.1 +
    equator φ 1 * (α (Fin.rev p.2) : ℂ) * dicke M (p.2 + 1) p.1

/-- Eq. (206): the economic machine `|0⟩ ↦ a|00⟩ + b|01⟩ + c|10⟩ + d|11⟩`,
`|1⟩ ↦ e|00⟩ + f|01⟩ + g|10⟩ + h|11⟩` with `m = (a, b, c, d, e, f, g, h)`, applied to the
equatorial qubit `(|0⟩ + e^{iφ}|1⟩)/√2`. -/
def econOut (m : Fin 8 → ℂ) (φ : ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun p => equator φ 0 * m ⟨2 * (p.1 : ℕ) + (p.2 : ℕ), by have := p.1.isLt; have := p.2.isLt; omega⟩ +
    equator φ 1 * m ⟨4 + 2 * (p.1 : ℕ) + (p.2 : ℕ), by have := p.1.isLt; have := p.2.isLt; omega⟩

/-- `F_A(φ) = ⟨ψ(φ)|ρ_A|ψ(φ)⟩` for the first output qubit of (206) (Eq. (207)). -/
def econFA (m : Fin 8 → ℂ) (φ : ℝ) : ℝ :=
  (expect (QAlgorithms.traceRight (ketbra (econOut m φ) (econOut m φ))) (equator φ)).re

/-- The constraints of (206) (orthonormal images) and the symmetric-subspace conditions
`b = c`, `f = g`. -/
def econValid (m : Fin 8 → ℂ) : Prop :=
  ‖m 0‖ ^ 2 + ‖m 1‖ ^ 2 + ‖m 2‖ ^ 2 + ‖m 3‖ ^ 2 = 1 ∧
  ‖m 4‖ ^ 2 + ‖m 5‖ ^ 2 + ‖m 6‖ ^ 2 + ‖m 7‖ ^ 2 = 1 ∧
  m 0 * starRingEnd ℂ (m 4) + m 1 * starRingEnd ℂ (m 5) + m 2 * starRingEnd ℂ (m 6) +
    m 3 * starRingEnd ℂ (m 7) = 0 ∧
  m 1 = m 2 ∧ m 5 = m 6

/-- `ec* + fd*` (so `λ₁ = |·|/2`, `ψ₁ = arg ·`). -/
def econZ1 (m : Fin 8 → ℂ) : ℂ := m 4 * starRingEnd ℂ (m 2) + m 5 * starRingEnd ℂ (m 3)

/-- `ac* + eg* + bd* + fh*` (so `λ₂ = |·|/2`, `ψ₂ = arg ·`). -/
def econZ2 (m : Fin 8 → ℂ) : ℂ :=
  m 0 * starRingEnd ℂ (m 2) + m 4 * starRingEnd ℂ (m 6) + m 1 * starRingEnd ℂ (m 3) +
    m 5 * starRingEnd ℂ (m 7)

/-- `λ₃ = 1/2 + Re(ag* + bh*)/2`. -/
def econLam3 (m : Fin 8 → ℂ) : ℝ :=
  1 / 2 + (m 0 * starRingEnd ℂ (m 6) + m 1 * starRingEnd ℂ (m 7)).re / 2

end QCloneFan


