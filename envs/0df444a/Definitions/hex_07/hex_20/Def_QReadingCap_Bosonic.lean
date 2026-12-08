-- Prove2me | Definitions.hex_07.hex_20.Def_QReadingCap_Bosonic
-- name    : QReadingCap_Bosonic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:22.46794+00:00
-- url     : https://prove2.me/theorems/0720edb7-017e-5535-94e0-64c022d42e4c
-- title:
--   Thermal states, the beamsplitter, thermal and beamsplitter memory cells, energy-constrained reading capacity and $g(y)$
-- statement:
--   One bosonic mode is $\ell^2(\mathbb N)$ with Fock basis $|k\rangle$; nothing is truncated.
--
--   - $\theta(N)=\frac1{N+1}\sum_k\big(\frac N{N+1}\big)^k|k\rangle\langle k|$ (VI.33).
--   - The beamsplitter unitary $U_\eta$ of $\hat b=\sqrt\eta\hat a+\sqrt{1-\eta}\hat e$, $\hat e'=-\sqrt{1-\eta}\hat a+\sqrt\eta\hat e$ (VI.31)–(VI.32), by its Fock matrix: $U|m\rangle_a|n\rangle_e=\frac{1}{\sqrt{m!n!}}(\sqrt\eta\hat b^\dagger-\sqrt{1-\eta}\hat e'^\dagger)^m(\sqrt{1-\eta}\hat b^\dagger+\sqrt\eta\hat e'^\dagger)^n|0,0\rangle$.
--   - Thermal channel $E^{N,\eta}(\rho)=\operatorname{Tr}_{E'}[U_\eta(\rho\otimes\theta(N))U_\eta^\dagger]$; pure loss is $N=0$; thermal memory cell $\{E^{\nu(x),\eta}\}_x$.
--   - Phase rotation $e^{i\varphi\hat n}\rho e^{-i\varphi\hat n}$; beamsplitter memory cell $\{(\text{phase }\varphi_x)\circ(\text{pure loss }\eta_x)\}_x$.
--   - $\operatorname{Tr}[\hat n\rho]=\sum_kk\rho_{kk}\in[0,\infty]$; $g(y)=(y+1)\log_2(y+1)-y\log_2y$.
--   - Reading capacity with separable registers $\ell^2(\mathbb N)$ and no energy constraint; **energy-constrained capacity** $C(\mathcal B_X,\hat H,N_S)$: protocols in which, for every call, the input on $B'$ averaged over the uniformly distributed messages has $\operatorname{Tr}[\hat n\rho]\le N_S$.
--
--   **Formalization Note** "Defined in the obvious way" (p. 11) is read as the per-call average over messages. Any separable register is isometric to a subspace of $\ell^2(\mathbb N)$, so one register type loses no protocol.
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Section V-C (p. 11, (V.82)–(V.86)) and Section VI-B (p. 13, (VI.31)–(VI.33))

import Mathlib
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
import Definitions.hex_67.hex_58.Def_QReadingCap_Protocols

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3,
Section V-C (p. 11, (V.82)–(V.86): beamsplitter memory cell, energy-constrained reading capacity,
`g`) and Section VI-B (p. 13, (VI.31)–(VI.33): beamsplitter interaction, thermal states, thermal
memory cell). One bosonic mode is `ℓ²(ℕ)` with the photon-number (Fock) basis `|k⟩`; operators are
matrices `Matrix ℕ ℕ ℂ`, two modes are indexed by `ℕ × ℕ`. Nothing is truncated.

* `thermalState N = θ(N) = (N+1)⁻¹ ∑_k (N/(N+1))^k |k⟩⟨k|`, Eq. (VI.33) (`θ(0) = |0⟩⟨0|`).
* `bsMatrix η`: the Fock matrix of the beamsplitter unitary `U_η` defined by the Heisenberg relations
  `b̂ = √η â + √(1−η) ê`, `ê' = −√(1−η) â + √η ê` (VI.31)–(VI.32). Inverting them,
  `â† = √η b̂† − √(1−η) ê'†` and `ê† = √(1−η) b̂† + √η ê'†`, so
  `U|m⟩_a|n⟩_e = (m! n!)^{−1/2} (√η b̂† − √(1−η) ê'†)^m (√(1−η) b̂† + √η ê'†)^n |0⟩_b|0⟩_{e'}`,
  whose coefficient on `|k⟩_b|l⟩_{e'}` (`k + l = m + n`) is
  `√(k! l!/(m! n!)) ∑_j C(m,j) C(n,k−j) (√η)^j (−√(1−η))^{m−j} (√(1−η))^{k−j} (√η)^{n−k+j}`.
* `thermalChannel η N ρ = Tr_{E'}[U_η (ρ ⊗ θ(N)) U_η†]`: the thermal channel `E^{x,η}` with excess
  noise `x = N`; `pureLoss η = thermalChannel η 0`.
* `phaseRot φ ρ = e^{iφn̂} ρ e^{−iφn̂}`; `bsCell η φ = {phaseRot φ_x ∘ pureLoss η_x}_x`, the
  beamsplitter memory cell (`x` = transmissivity and phase).
* `energy ρ = Tr[n̂ ρ] = ∑_k k ρ_kk ∈ [0, ∞]`.
* `readingCapacityBos N`: the reading capacity `C` with separable registers (`ℓ²(ℕ)`), no energy
  constraint; `energyConstrainedCapacity N N_S`: the same with the constraint that for every call the
  input on `B'`, averaged over the (uniformly distributed) messages, has energy at most `N_S`.
* `gEnt y = (y+1) log₂(y+1) − y log₂ y` (`0 log 0 = 0`).
-/

open scoped Matrix ComplexConjugate ENNReal

noncomputable section

namespace QReadingCap

attribute [local instance] Classical.propDecidable

/-- Thermal state of mean photon number `N ≥ 0`, Eq. (VI.33):
`θ(N) = (N+1)⁻¹ ∑_k (N/(N+1))^k |k⟩⟨k|`. -/
def thermalState (N : ℝ) : Matrix ℕ ℕ ℂ :=
  fun i j => if i = j then (((N + 1)⁻¹ * (N / (N + 1)) ^ i : ℝ) : ℂ) else 0

/-- Fock-basis matrix `⟨k, l| U_η |m, n⟩` of the beamsplitter unitary of (VI.31)–(VI.32)
(input modes `a` (Bob's `B'`) and `e` (environment `E`), output modes `b` (Bob's `B`) and `e'`
(environment `E'`), the first mode on the left). -/
def bsMatrix (η : ℝ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  fun out inp =>
    if out.1 + out.2 = inp.1 + inp.2 then
      ((Real.sqrt ((out.1.factorial * out.2.factorial : ℝ) /
          (inp.1.factorial * inp.2.factorial : ℝ)) *
        ∑ j ∈ Finset.range (min inp.1 out.1 + 1),
          (inp.1.choose j : ℝ) * (inp.2.choose (out.1 - j) : ℝ) * Real.sqrt η ^ j *
            (-Real.sqrt (1 - η)) ^ (inp.1 - j) * Real.sqrt (1 - η) ^ (out.1 - j) *
            Real.sqrt η ^ (inp.2 - (out.1 - j)) : ℝ) : ℂ)
    else 0

/-- Thermal channel `E^{N,η}(ρ) = Tr_{E'}[U_η (ρ ⊗ θ(N)) U_η†]` (Section VI-B), entrywise. -/
def thermalChannel (η N : ℝ) (ρ : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ :=
  fun k k' => ∑' l, ∑' p : ℕ × ℕ, ∑' p' : ℕ × ℕ,
    bsMatrix η (k, l) p * (ρ p.1 p'.1 * thermalState N p.2 p'.2) * conj (bsMatrix η (k', l) p')

/-- Pure-loss channel of transmissivity `η`: the thermal channel with the vacuum `θ(0)`. -/
def pureLoss (η : ℝ) (ρ : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ :=
  thermalChannel η 0 ρ

/-- Thermal memory cell `E_{X,η} = {E^{x,η}}_x` (Section VI-B, p. 13): known transmissivity `η`,
the letter `x` has excess noise `ν x` (the mean photon number of the environment state). -/
def thermalCell {χ : Type} (η : ℝ) (ν : χ → ℝ) : Cell χ ℕ ℕ :=
  fun x ρ => thermalChannel η (ν x) ρ

/-- Phase rotation `e^{iφn̂} ρ e^{−iφn̂}`, entrywise `e^{iφ(k−l)} ρ_{kl}`. -/
def phaseRot (φ : ℝ) (ρ : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ :=
  fun k l => Complex.exp (Complex.I * φ * ((k : ℂ) - (l : ℂ))) * ρ k l

/-- Beamsplitter memory cell `B_X = {B^x}_x` (Section V-C, p. 11, [63, Eqs. (5)–(6)]): the letter `x`
has transmissivity `η x` and phase `φ x`, `B^x = (phase φ_x) ∘ (pure loss η_x)`. -/
def bsCell {χ : Type} (η φ : χ → ℝ) : Cell χ ℕ ℕ :=
  fun x ρ => phaseRot (φ x) (pureLoss (η x) ρ)

/-- Mean photon number `Tr[n̂ ρ] = ∑_k k ρ_kk ∈ [0, ∞]` of a single-mode state. -/
def energy (ρ : Matrix ℕ ℕ ℂ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * (ρ k k).re)

/-- `g(y) = (y+1) log₂(y+1) − y log₂ y` (with `0 log 0 = 0`), the entropy in bits of `θ(y)`. -/
def gEnt (y : ℝ) : ℝ :=
  (y + 1) * Real.logb 2 (y + 1) - y * Real.logb 2 y

/-- Quantum reading capacity of a single-mode memory cell (adaptive strategies, Definitions 6–8),
with separable registers `ℓ²(ℕ)` and no energy constraint. -/
def readingCapacityBos {χ : Type} (N : Cell χ ℕ ℕ) : EReal :=
  capacityOf (HasCode ℕ N)

/-- Energy-constrained reading protocols (Section V-C, p. 11): as `HasCode ℕ`, and for every call
`i < n` the input on `B'_i`, averaged over the uniformly distributed messages, has mean photon number
at most `N_S`: `(1/|M|) ∑_m Tr[n̂ ρ^{i,m}_{B'_i}] ≤ N_S`. -/
def codesEnergy {χ : Type} (N : Cell χ ℕ ℕ) (NS : ℝ) (n m : ℕ) (s : ℝ) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧ ∃ S : Strategy ℕ ℕ ℕ (Fin m), S.IsValid ∧
    ∃ enc : Fin m → Fin n → χ, s ≤ succProb S N enc ∧
      ∀ i : Fin n, ∑ j : Fin m,
          energy (trL (preState S N i (fun t => enc j (Fin.castLE i.isLt.le t)))) ≤
        ENNReal.ofReal (m * NS)

/-- Energy-constrained quantum reading capacity `C(B_X, Ĥ, N_S)` (Section V-C, p. 11). -/
def energyConstrainedCapacity {χ : Type} (N : Cell χ ℕ ℕ) (NS : ℝ) : EReal :=
  capacityOf (codesEnergy N NS)

end QReadingCap


