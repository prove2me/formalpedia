-- Prove2me | Definitions.hex_ff.hex_d3.Def_BosonicChannelCLT_Main_Capacity
-- name    : BosonicChannelCLT_Main_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:25.413596+00:00
-- url     : https://prove2.me/theorems/ffd35120-c4eb-584a-af0c-9238babfa991
-- title:
--   Energy-constrained coherent information $\tilde Q(\mathcal N,E)$ and quantum capacity $C_Q(\mathcal N,E)$
-- statement:
--   Let $\mathcal N$ be a channel on $\ell^2(\iota)$ (system $A\to B$). Each basis vector $|i\rangle$ carries a photon number $\mathrm{en}(i)$; on $n$ modes this is the total photon number $\sum_j m_j$.
--
--   1. A **pure input** is a unit vector $\psi\in\ell^2(\iota\times\iota)$ on $R\otimes A$, where the reference $R$ is a copy of $A$. Its energy is $\operatorname{Tr}[\psi\psi^\dagger N_A]=\sum_{r,a}|\psi(r,a)|^2\mathrm{en}(a)$.
--   2. With $\omega_{RB}=(\mathrm{id}_R\otimes\mathcal N)(\psi\psi^\dagger)$ and $\omega_B=\operatorname{Tr}_R\omega_{RB}$, the **coherent information** is $I(R\rangle B)_\omega=S(\omega_B)-S(\omega_{RB})$.
--   3. The **energy-constrained coherent information** (Eq. (14)) is
--   $$\tilde Q(\mathcal N,E)=\sup\{I(R\rangle B)_\omega:\ \operatorname{Tr}[\psi\psi^\dagger N_A]\le E\}.$$
--   4. The **energy-constrained quantum capacity** (Eq. (15)) is $C_Q(\mathcal N,E)=\lim_n\frac1n\tilde Q(\mathcal N^{\otimes n},nE)$, where the constraint on $A^n$ bounds the total photon number by $nE$. Lean provides its lower and upper versions, the $\liminf$ and $\limsup$ of $\frac1n\tilde Q(\mathcal N^{\otimes n},nE)$.
--
--   **Formalization Note** Values are extended reals and entropies lie in $[0,\infty]$. Lean's convention gives $\infty-\infty=-\infty$, but in the paper's setting (finite-energy inputs, and channels whose outputs then have finite energy) both entropies are finite. Taking $R$ to be a copy of $A$ loses nothing, because every pure state on $R\otimes A$ has a Schmidt decomposition supported on such a copy. When the limit (15) exists, which superadditivity guarantees, $\liminf=\limsup=C_Q$.
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Energy-constrained quantum capacity, p. 5, Eqs. (14)–(15)

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators

/-!
# Energy-constrained coherent information and quantum capacity

Mehrabi, Lami, Wilde, *Central Limit Theorem for Bosonic Quantum Channels*, arXiv:2605.16782v1,
Energy-constrained quantum capacity, p. 5, Eqs. (14)–(15).

A channel `N` acts on `ℓ²(ι)` (system `A → B`); `en : ι → ℝ` is the photon number of the basis
vector `|i⟩` (for `n` modes, `en m = ∑ⱼ mⱼ`). The reference system `R` is a copy of `ℓ²(ι)`: every
pure state on `R ⊗ A` with an arbitrary separable `R` has a Schmidt decomposition supported on a
copy of `A`, so this loses no input.

* `pureProj ψ = |ψ⟩⟨ψ|` for a unit vector `ψ ∈ ℓ²(ι × ι)` (indices `(r, a)`).
* `idTensor N X = (id_R ⊗ N)(X)`, applied blockwise; `ptraceRef` traces out `R`.
* `coherentInfo N ψ = I(R⟩B)_ω = S(ω_B) − S(ω_{RB})` with `ω = (id_R ⊗ N)(ψψ†)`, in `EReal`
  (finite whenever both entropies are finite).
* `Qtilde N en E = Q̃(N, E) = sup { I(R⟩B) : ψ pure, Tr[ψψ† N_A] ≤ E }` (Eq. (14)).
* `capLower N E`, `capUpper N E`: `liminf` and `limsup` of `(1/n) Q̃(N^{⊗n}, nE)`; the capacity
  `C_Q(N, E)` of Eq. (15) is their common value whenever the limit exists.
-/

noncomputable section

open scoped ENNReal ComplexConjugate
open Filter

namespace BosonicChannelCLT.Main

attribute [local instance] Classical.propDecidable

variable {ι : Type*}

/-- `ψ` is a unit vector of `ℓ²(ι × ι)`. -/
def IsUnitVec (ψ : ι × ι → ℂ) : Prop := ∑' p, ‖ψ p‖ₑ ^ 2 = 1

/-- The pure state `|ψ⟩⟨ψ|`. -/
def pureProj (ψ : ι × ι → ℂ) : Matrix (ι × ι) (ι × ι) ℂ := fun p q => ψ p * conj (ψ q)

/-- `(id_R ⊗ N)(X)`: `N` applied to every block `X^{rr'} = (X_{(r,a),(r',a')})_{a,a'}`. -/
def idTensor (N : Matrix ι ι ℂ → Matrix ι ι ℂ) (X : Matrix (ι × ι) (ι × ι) ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => N (fun a a' => X (p.1, a) (q.1, a')) p.2 q.2

/-- Partial trace over the reference system `R` (first factor). -/
def ptraceRef (X : Matrix (ι × ι) (ι × ι) ℂ) : Matrix ι ι ℂ := fun a a' => ∑' r, X (r, a) (r, a')

/-- Coherent information `I(R⟩B)_ω = S(ω_B) − S(ω_{RB})`, `ω_{RB} = (id_R ⊗ N)(|ψ⟩⟨ψ|)`, as an
extended real (both entropies in `[0, ∞]`). -/
def coherentInfo (N : Matrix ι ι ℂ → Matrix ι ι ℂ) (ψ : ι × ι → ℂ) : EReal :=
  let ω := idTensor N (pureProj ψ)
  ((vnEntropy (ptraceRef ω) : ℝ≥0∞) : EReal) - ((vnEntropy ω : ℝ≥0∞) : EReal)

/-- Mean photon number `Tr[|ψ⟩⟨ψ| N_A] = ∑_{(r,a)} |ψ(r,a)|² en(a)` of the `A` part. -/
def inputEnergy (en : ι → ℝ) (ψ : ι × ι → ℂ) : ℝ≥0∞ :=
  ∑' p, ‖ψ p‖ₑ ^ 2 * ENNReal.ofReal (en p.2)

/-- Energy-constrained coherent information of `N` (Eq. (14)):
`Q̃(N, E) = sup { I(R⟩B)_{(id ⊗ N)(ψψ†)} : ψ unit vector, Tr[ψψ† N_A] ≤ E }`. -/
def Qtilde (N : Matrix ι ι ℂ → Matrix ι ι ℂ) (en : ι → ℝ) (E : ℝ) : EReal :=
  ⨆ (ψ : ι × ι → ℂ) (_ : IsUnitVec ψ) (_ : inputEnergy en ψ ≤ ENNReal.ofReal E), coherentInfo N ψ

/-- Total photon number `∑ⱼ mⱼ` of an `n`-mode Fock basis vector `|m⟩`. -/
def photonN {n : ℕ} (m : Fin n → ℕ) : ℝ := ∑ j, (m j : ℝ)

/-- Lower energy-constrained quantum capacity:
`liminf_{n→∞} (1/n) Q̃(N^{⊗n}, nE)` (total photon number of `Aⁿ` at most `nE`). -/
def capLower (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (E : ℝ) : EReal :=
  liminf (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * Qtilde (tensorPow N n) photonN (n * E)) atTop

/-- Upper energy-constrained quantum capacity:
`limsup_{n→∞} (1/n) Q̃(N^{⊗n}, nE)`. -/
def capUpper (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (E : ℝ) : EReal :=
  limsup (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * Qtilde (tensorPow N n) photonN (n * E)) atTop

end BosonicChannelCLT.Main


