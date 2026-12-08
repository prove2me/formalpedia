-- Prove2me | Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic
-- name    : DepolGaussian_Bosonic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:14.709881+00:00
-- url     : https://prove2.me/theorems/a84ce29d-1987-502b-ba59-9444a3f3f611
-- title:
--   Bosonic mode: pure-loss $\mathcal L_T$, amplifier $\mathcal A_G$, Dicke–Fock identification, cutoff diamond norm and the emergent thermal attenuator
-- statement:
--   A single bosonic mode is $\ell^2(\mathbb N)$ with Fock basis $|k\rangle$.
--
--   - The **pure-loss channel** $\mathcal L_T$ ($0\le T\le1$) has Kraus operators $K^u_T=\sum_k\sqrt{\binom ku T^{k-u}(1-T)^u}\,|k-u\rangle\langle k|$, $u\ge0$ (Eq. (I.14)).
--   - The **quantum-limited amplifier** $\mathcal A_G$ ($G\ge1$) has Kraus operators $A^t_G=\sum_k\sqrt{\binom{k+t}t\frac{(G-1)^t}{G^{k+t+1}}}\,|k+t\rangle\langle k|$, $t\ge0$ (Eq. (I.15)). Both act by $Y\mapsto\sum_tA_tYA_t^\dagger$, entrywise.
--   - $F_K=\operatorname{span}\{|0\rangle,\dots,|K\rangle\}$. An input within the excitation cutoff $K$ is an operator on $F_K$; it is placed in Fock space, or in $\mathrm{Sym}^M(\mathbb C^2)$ through $|k\rangle\mapsto|D^M_k\rangle$, and an operator on $\mathrm{Sym}^N(\mathbb C^2)$ is read in Fock space through $|D^N_j\rangle\mapsto|j\rangle$ (the paper's Dicke–Fock identification).
--   - The **diamond norm with cutoff** $\|\Phi\|_{\diamond,K}=\|\Phi|_{F_K}\|_\diamond$ (Definition IV.1), unhalved, in $[0,\infty]$.
--   - $\mathcal A_{(1+\eta)/(2\eta)}\circ\mathcal L_{(2\eta/(1+\eta))q}$ and the emergent channel $\mathcal G_\eta=\mathcal A_{(1+\eta)/(2\eta)}\circ\mathcal L_{2\eta^2/(1+\eta)}$, a thermal attenuator of transmissivity $\eta$ and environmental mean photon number $1/(2\eta)$.
--
--   **Formalization Note** Channel outputs are full infinite matrices on $\ell^2(\mathbb N)$ (never truncated). On inputs of finite Fock support every entry of $\sum_tA_tYA_t^\dagger$ is a finite sum. The channels are used only with $0<T<1$ and $G>1$ (or $G=(1+\eta)/(2\eta)$, $T\in(0,1)$).
-- source:
--   R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, G. Smith, A depolarizing choir sings in Gaussian harmony, arXiv:2609.39747v3, p. 2; Eqs. (I.14)-(I.15), p. 10; pp. 3-4; Definition IV.1, p. 17

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

open scoped ComplexConjugate

/-!
# Single bosonic mode: pure-loss and quantum-limited amplifier channels, the Dicke ↔ Fock
identification and the diamond norm with excitation cutoff

Ahmed et al., arXiv:2609.39747v3: p. 2 and Eqs. (I.14)–(I.15) p. 10 (`L_T`, `A_G`); p. 4 and
Definition IV.1 p. 17 (`‖·‖_{⋄,K}`, `F_K`); pp. 3–4 ("a natural mapping between the Dicke states
and the bosonic Fock states has been assumed").

* The single mode is `ℓ²(ℕ)` with Fock basis `|k⟩`; operators are matrices `Matrix ℕ ℕ ℂ`.
* `krausMap A Y = ∑ₜ Aₜ Y Aₜ†` (entrywise series).
* `pureLoss T` is `L_T` with Kraus operators `K^u_T = ∑_k √(C(k,u) T^{k−u} (1−T)^u) |k−u⟩⟨k|`
  (Eq. (I.14)), `0 ≤ T ≤ 1`.
* `amplifier G` is `A_G` with Kraus operators
  `A^t_G = ∑_k √(C(k+t,t) (G−1)^t / G^{k+t+1}) |k+t⟩⟨k|` (Eq. (I.15)), `G ≥ 1`.
* `F_K = span{|0⟩, …, |K⟩}`; an input with excitation cutoff `K` is a matrix on `Fin (K+1)`.
  `fockEmbed` places it in Fock space, `dickeEmbed` in `Sym^M(ℂ²)` via `|k⟩ ↦ |D^M_k⟩`, and
  `dickeToFock` sends an operator on `Sym^N(ℂ²)` to Fock space via `|D^N_j⟩ ↦ |j⟩`.
* `diamondK K Φ = ‖Φ|_{F_K}‖_⋄` for a map defined on `L(F_K)` (`diamondNorm`, unhalved).
* `thermalAtt η = A_{(1+η)/(2η)} ∘ L_{2η²/(1+η)}`, the emergent channel `G_η` (p. 4).
* `attOf η q = A_{(1+η)/(2η)} ∘ L_{(2η/(1+η)) q}` (Theorems 5, IV.2, Lemma IV.5).
-/

noncomputable section

namespace DepolGaussian

attribute [local instance] Classical.propDecidable

/-- The Kraus map `Y ↦ ∑ₜ Aₜ Y Aₜ†` on Fock-space operators, entrywise:
`(∑ₜ Aₜ Y Aₜ†)_{ij} = ∑ₜ ∑_{k,l} (Aₜ)_{ik} Y_{kl} conj((Aₜ)_{jl})`. -/
def krausMap (A : ℕ → Matrix ℕ ℕ ℂ) (Y : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ :=
  fun i j => ∑' t, ∑' k, ∑' l, A t i k * Y k l * conj (A t j l)

/-- Kraus operator `K^u_T = ∑_k √(C(k,u) T^{k−u} (1−T)^u) |k−u⟩⟨k|` of the pure-loss channel
(Eq. (I.14)). -/
def lossKraus (T : ℝ) (u : ℕ) : Matrix ℕ ℕ ℂ :=
  fun i k => if k = i + u then
    (Real.sqrt ((k.choose u : ℝ) * T ^ (k - u) * (1 - T) ^ u) : ℂ) else 0

/-- Kraus operator `A^t_G = ∑_k √(C(k+t,t) (G−1)^t / G^{k+t+1}) |k+t⟩⟨k|` of the
quantum-limited amplifier (Eq. (I.15)). -/
def ampKraus (G : ℝ) (t : ℕ) : Matrix ℕ ℕ ℂ :=
  fun i k => if i = k + t then
    (Real.sqrt (((k + t).choose t : ℝ) * (G - 1) ^ t / G ^ (k + t + 1)) : ℂ) else 0

/-- The bosonic pure-loss (attenuation) channel `L_T`, transmissivity `T ∈ [0,1]`. -/
def pureLoss (T : ℝ) (Y : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ := krausMap (lossKraus T) Y

/-- The bosonic quantum-limited amplifier `A_G`, gain `G ≥ 1`. -/
def amplifier (G : ℝ) (Y : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ := krausMap (ampKraus G) Y

/-- An operator on `F_K = span{|0⟩, …, |K⟩}` as a Fock-space operator. -/
def fockEmbed (K : ℕ) (X : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) : Matrix ℕ ℕ ℂ :=
  fun i j => if h : i < K + 1 ∧ j < K + 1 then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- An operator on `F_K = span{|D^M_0⟩, …, |D^M_K⟩} ⊆ Sym^M(ℂ²)` (Dicke ↔ Fock,
`|k⟩ ↦ |D^M_k⟩`) as an operator on `Sym^M(ℂ²)` in the Dicke basis (`K ≤ M`). -/
def dickeEmbed (K M : ℕ) (X : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  fun i j => if h : (i : ℕ) < K + 1 ∧ (j : ℕ) < K + 1 then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- An operator on `Sym^N(ℂ²)` (Dicke basis) as a Fock-space operator, `|D^N_j⟩ ↦ |j⟩`. -/
def dickeToFock (N : ℕ) (Y : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : Matrix ℕ ℕ ℂ :=
  fun i j => if h : i < N + 1 ∧ j < N + 1 then Y ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- A map `Φ : L(Sym^M(ℂ²)) → L(Sym^N(ℂ²))` restricted to inputs on `F_K` and with output read
in Fock space (Dicke ↔ Fock on input and output). -/
def cutDicke (K M N : ℕ)
    (Φ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (X : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) : Matrix ℕ ℕ ℂ :=
  dickeToFock N (Φ (dickeEmbed K M X))

/-- A map on Fock-space operators restricted to inputs on `F_K`. -/
def cutFock (K : ℕ) (Ψ : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ)
    (X : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) : Matrix ℕ ℕ ℂ :=
  Ψ (fockEmbed K X)

/-- Diamond norm with excitation cutoff `K` (Definition IV.1): `‖Φ‖_{⋄,K} = ‖Φ|_{F_K}‖_⋄` for a
map given on `L(F_K)`; unhalved. -/
def diamondK (K : ℕ) (Φ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ → Matrix ℕ ℕ ℂ) : ENNReal :=
  diamondNorm Φ

/-- The Gaussian channel `A_{(1+η)/(2η)} ∘ L_{(2η/(1+η)) q}` (Theorems 5, IV.2 with
`q = N/M`). -/
def attOf (η q : ℝ) (Y : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ :=
  amplifier ((1 + η) / (2 * η)) (pureLoss (2 * η / (1 + η) * q) Y)

/-- The emergent thermal attenuator `G_η = A_{(1+η)/(2η)} ∘ L_{2η²/(1+η)}` (p. 4), of
transmissivity `η` and environmental mean photon number `1/(2η)`. -/
def thermalAtt (η : ℝ) (Y : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ :=
  amplifier ((1 + η) / (2 * η)) (pureLoss (2 * η ^ 2 / (1 + η)) Y)

end DepolGaussian


