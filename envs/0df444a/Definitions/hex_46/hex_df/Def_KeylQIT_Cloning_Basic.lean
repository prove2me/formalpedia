-- Prove2me | Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic
-- name    : KeylQIT_Cloning_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:55.039397+00:00
-- url     : https://prove2.me/theorems/46dfad7e-6180-58d8-9191-044aedce34aa
-- title:
--   Heisenberg channels, channels of the form (7.40), figures of merit (7.1)–(7.9), optimal values (7.10) and the Werner cloner (7.41)
-- statement:
--   Let $\mathcal H=\mathbb C^d$. The space $\mathcal H^{\otimes n}$ has the basis indexed by words $i:\{0,\dots,n-1\}\to\{0,\dots,d-1\}$; operators on it are complex matrices indexed by words. $X^{\otimes n}$, the permutation unitaries $V_p$, the projection $S_n=\frac1{n!}\sum_{p\in S_n}V_p$ onto the Bose subspace $\mathcal H_+^{\otimes n}$, $d[n]=\dim\mathcal H_+^{\otimes n}=\binom{n+d-1}{n}$ and $|\psi\rangle\langle\psi|$ are the published definitions of `MixedCloning.Optimal`.
--
--   - A map $T:\mathcal B(\mathcal H_1)\to\mathcal B(\mathcal H_2)$ is **completely positive** if $T\otimes\mathrm{Id}:\mathcal B(\mathcal H_1\otimes\mathbb C^r)\to\mathcal B(\mathcal H_2\otimes\mathbb C^r)$ maps positive operators to positive operators for every $r$; a **channel** (Heisenberg picture) is a linear, completely positive, unital map ($T(1)=1$).
--   - A **channel of the form (7.40)**, $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H_+^{\otimes N})$, is written as a linear completely positive map into $\mathcal B(\mathcal H^{\otimes N})$ with $S_NT(A)S_N=T(A)$ for all $A$ and $T(1)=S_N$.
--   - The Heisenberg dual of a Schrödinger map $\Phi$ is the map $T$ with $T(A)_{xy}=\operatorname{tr}(\Phi(|y\rangle\langle x|)A)$, i.e. $\operatorname{tr}(T(A)\rho)=\operatorname{tr}(A\,\Phi(\rho))$.
--   - $\sigma^{(j)}=1^{\otimes(j-1)}\otimes\sigma\otimes1^{\otimes(M-j)}$ (7.1) is $\sigma$ on the output site $j$, and $\rho\otimes1\in\mathcal B(\mathcal H^{\otimes M})$ is $\rho\in\mathcal B(\mathcal H^{\otimes N})$ on the first $N$ sites ($N\le M$).
--   - For a device $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$, input map $\iota$ and target map $\tau$ (pure state $\mapsto$ operator), the one-particle figure of merit is $\inf_{j}\inf_{\|\psi\|=1}\operatorname{Re}\operatorname{tr}\big(T(\tau(\psi)^{(j)})\,\iota(\psi)^{\otimes N}\big)$, $j$ over the $M$ output sites, and the all-particle one is $\inf_{\|\psi\|=1}\operatorname{Re}\operatorname{tr}\big(T(\tau(\psi)^{\otimes M})\,\iota(\psi)^{\otimes N}\big)$ (the form (7.38) of (7.2)).
--   - $F_{c,1},F_{c,\rm all}$ (7.2), (7.3): $\iota=\tau=|\psi\rangle\langle\psi|$. $F_{R,1},F_{R,\rm all}$ (7.5), (7.6): $\iota(\psi)=R^*\sigma=\vartheta\sigma+(1-\vartheta)1/d$ (7.4), $\tau=\sigma$. $F_{\theta,1},F_{\theta,\rm all}$ (7.8), (7.9), qubits: $\iota=\sigma$, $\tau=\Theta\sigma=\sigma^\perp=1-\sigma$ (the universal NOT).
--   - The optimal values (7.10): $F_{c,1}(N,M)$, $F_{c,\rm all}(N,M)$, $F_{R,1}(N,M)$ and $F_{R,\rm all}(N,M)$, the suprema of $F_{c,1}(T)$, $F_{c,\rm all}(T)$, $F_{R,1}(T)$, $F_{R,\rm all}(T)$ over all channels $T:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$.
--   - The **Werner cloner** (7.41): $\hat T^*(\rho)=\frac{d[N]}{d[M]}S_M(\rho\otimes1)S_M$ for $N\le M$, and $\hat T$ its Heisenberg dual.
--
--   **Formalization Note** Sites are indexed from $0$. Pure states are $|\psi\rangle\langle\psi|$ for unit vectors $\psi$ ($\sum_i|\psi_i|^2=1$). The traces are real for completely positive $T$; the real part is taken. Infima and suprema are real `iInf`/`sSup`: for $d\ge1$ and $M\ge1$ the index sets are nonempty, the fidelity of any linear $T$ is a continuous function on a compact set (so bounded), and for $0\le\vartheta\le1$ the channel fidelities lie in $[0,1]$, so the suprema are true suprema. (7.2), (7.5) and (7.8) print $j=1,\dots,N$; $\sigma^{(j)}\in\mathcal B(\mathcal H^{\otimes M})$ requires $j\le M$, and $j$ runs over the $M$ outputs. (7.10) prints $\inf_T$; the text calls it the maximal value and a supremum. (7.7) prints $\Theta\psi=\bar\alpha|0\rangle-\bar\beta|1\rangle$, which fixes $|0\rangle$; the UNOT is defined by its stated property $\sigma\mapsto\sigma^\perp$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 7.1.1 and Equation (7.10), pp. 94–96; Equation (7.40) and Theorem 7.2.1, p. 100

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model

/-!
# Channels, the figures of merit of Section 7.1 and the Werner cloner (7.41)

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Chapter 7:
Subsection 7.1.1 (pp. 94–95, Equations (7.1)–(7.9)), Equation (7.10) (p. 95–96),
Equation (7.40) and Theorem 7.2.1 (p. 100).

The one-particle Hilbert space is `H = ℂ^d`; `H^{⊗n}` has the basis of words `Fin n → Fin d`
(`MixedCloning.Optimal.Word`), and operators on it are the matrices
`MixedCloning.Optimal.Op (Word (Fin d) n)`. Tensor powers `X^{⊗n}`, the permutation unitaries
`V_p`, the projection `S_n` onto the symmetric (Bose) subspace `H_+^{⊗n}`, the dimension
`d[n] = dim H_+^{⊗n} = binom(n + d − 1, n)` and the rank-one projection `|ψ⟩⟨ψ|` are the published
definitions of `Definitions.Def_MixedCloning_Optimal_Model`.

Channels are in the Heisenberg picture (Keyl, p. 20): a device with `N` inputs and `M` outputs is
a unital completely positive map `T : B(H^{⊗M}) → B(H^{⊗N})`; its Schrödinger dual `T*` is
determined by `tr(T(A) ρ) = tr(A T*(ρ))`.
-/

noncomputable section

namespace KeylQIT.Cloning

open Matrix MixedCloning.Optimal
open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

/-- `T ⊗ Id : B(H₁ ⊗ ℂ^r) → B(H₂ ⊗ ℂ^r)` for a map `T : B(H₁) → B(H₂)`, with `B(H ⊗ ℂ^r)` written
as matrices on `H × Fin r`: the block `(p, q)` of the output is `T` applied to the block `(p, q)`
of the input. -/
def tensorId {n1 n2 : Type} (T : Matrix n1 n1 ℂ → Matrix n2 n2 ℂ) (r : ℕ)
    (A : Matrix (n1 × Fin r) (n1 × Fin r) ℂ) : Matrix (n2 × Fin r) (n2 × Fin r) ℂ :=
  fun p q => T (fun i j => A (i, p.2) (j, q.2)) p.1 q.1

/-- **Completely positive map** (Keyl, Definition 2.3.1 (2), p. 20): `T ⊗ Id` maps positive
operators to positive operators for every `r ∈ ℕ`. -/
def IsCompletelyPositive {n1 n2 : Type} [Fintype n1] [Fintype n2]
    (T : Matrix n1 n1 ℂ → Matrix n2 n2 ℂ) : Prop :=
  ∀ (r : ℕ) (A : Matrix (n1 × Fin r) (n1 × Fin r) ℂ), A.PosSemidef → (tensorId T r A).PosSemidef

/-- **Channel** in the Heisenberg picture (Keyl, Subsection 2.3.1, p. 20): a linear, completely
positive, unital map `T : B(H₁) → B(H₂)`. -/
def IsChannel {n1 n2 : Type} [Fintype n1] [Fintype n2] [DecidableEq n1] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ → Matrix n2 n2 ℂ) : Prop :=
  IsLinearMap ℂ T ∧ IsCompletelyPositive T ∧ T 1 = 1

/-- **A channel of the form (7.40)**, `T : B(H^{⊗M}) → B(H_+^{⊗N})` (Keyl, p. 100), written as a
map into `B(H^{⊗N})` whose values live on the Bose subspace: `T` is linear and completely
positive, `T(A) = S_N T(A) S_N` for every `A`, and `T(1) = S_N` (the unit of `B(H_+^{⊗N})`). -/
def IsBoseChannel (d N M : ℕ)
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : Prop :=
  IsLinearMap ℂ T ∧ IsCompletelyPositive T ∧
    (∀ A, symProjector (Fin d) N * T A * symProjector (Fin d) N = T A) ∧
    T 1 = symProjector (Fin d) N

/-- The Heisenberg-picture map `T` of a (linear) Schrödinger-picture map `Φ = T*`, determined by
the duality `tr(T(A) ρ) = tr(A Φ(ρ))`: `T(A)_{x y} = tr(Φ(|y⟩⟨x|) A)`. -/
def heisenbergDual {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (Φ : Matrix X X ℂ → Matrix Y Y ℂ) : Matrix Y Y ℂ → Matrix X X ℂ :=
  fun A => Matrix.of fun x y => (Φ (Matrix.single y x 1) * A).trace

/-- Unit vectors `ψ ∈ H = ℂ^d`; the pure states of `H` are the projections `σ = |ψ⟩⟨ψ|`. -/
def UnitVec (d : ℕ) : Type := {ψ : Fin d → ℂ // ∑ i, Complex.normSq (ψ i) = 1}

/-- `σ^{(j)} = 1^{⊗(j−1)} ⊗ σ ⊗ 1^{⊗(M−j)} ∈ B(H^{⊗M})` (Equation (7.1), p. 94): `σ` acting on the
output site `j` (sites indexed from `0`). -/
def atSite {d M : ℕ} (j : Fin M) (σ : Op (Fin d)) : Op (Word (Fin d) M) :=
  fun i i' => if ∀ t, t ≠ j → i t = i' t then σ (i j) (i' j) else 0

/-- `ρ ⊗ 1 ∈ B(H^{⊗M})` for `ρ ∈ B(H^{⊗N})`, `N ≤ M`: `ρ` on the first `N` sites and the identity
on the last `M − N` sites. -/
def tensorOne {a : Type} {N M : ℕ} (h : N ≤ M) (ρ : Op (Word a N)) : Op (Word a M) :=
  fun i i' =>
    if ∀ t : Fin M, N ≤ t.val → i t = i' t then
      ρ (fun t => i (Fin.castLE h t)) (fun t => i' (Fin.castLE h t))
    else 0

/-! ### Figures of merit (Subsection 7.1.1) -/

/-- The generic one-particle figure of merit
`inf_j inf_{ψ} tr(τ(ψ)^{(j)} T*(ι(ψ)^{⊗N})) = inf_j inf_ψ tr(T(τ(ψ)^{(j)}) ι(ψ)^{⊗N})`, the
infimum over the `M` output sites `j` and all unit vectors `ψ`, for the input `ι(ψ)` and the
target `τ(ψ)` (Equations (7.2), (7.5), (7.8), in the form (7.38)). -/
def fidOne {d N M : ℕ} (inp tgt : (Fin d → ℂ) → Op (Fin d))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : ℝ :=
  ⨅ p : Fin M × UnitVec d,
    (T (atSite p.1 (tgt p.2.1)) * tensorPower N (inp p.2.1)).trace.re

/-- The generic all-particle figure of merit
`inf_ψ tr(τ(ψ)^{⊗M} T*(ι(ψ)^{⊗N})) = inf_ψ tr(T(τ(ψ)^{⊗M}) ι(ψ)^{⊗N})`
(Equations (7.3), (7.6), (7.9)). -/
def fidAll {d N M : ℕ} (inp tgt : (Fin d → ℂ) → Op (Fin d))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : ℝ :=
  ⨅ ψ : UnitVec d, (T (tensorPower M (tgt ψ.1)) * tensorPower N (inp ψ.1)).trace.re

/-- The depolarizing channel (7.4) on a pure state: `R*σ = ϑ σ + (1 − ϑ) 1/d`, `σ = |ψ⟩⟨ψ|`. -/
def depolarized (d : ℕ) (ϑ : ℝ) (ψ : Fin d → ℂ) : Op (Fin d) :=
  (ϑ : ℂ) • MixedCloning.Optimal.pure ψ + (((1 - ϑ) / d : ℝ) : ℂ) • (1 : Op (Fin d))

/-- The universal NOT on qubits (Keyl, p. 95): the pure state `σ = |ψ⟩⟨ψ|` (`‖ψ‖ = 1`) is mapped to
its orthocomplement `σ^⊥ = 1 − σ`. -/
def unot (ψ : Fin 2 → ℂ) : Op (Fin 2) := 1 - MixedCloning.Optimal.pure ψ

/-- `F_{c,1}(T)`, Equation (7.2): the worst one-particle cloning fidelity. -/
def Fc1 {d N M : ℕ} (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : ℝ :=
  fidOne MixedCloning.Optimal.pure MixedCloning.Optimal.pure T

/-- `F_{c,all}(T)`, Equation (7.3): the worst all-particle cloning fidelity. -/
def FcAll {d N M : ℕ} (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : ℝ :=
  fidAll MixedCloning.Optimal.pure MixedCloning.Optimal.pure T

/-- `F_{R,1}(T)`, Equation (7.5): the worst one-particle purification fidelity for inputs
`(R*σ)^{⊗N}`. -/
def FR1 {d N M : ℕ} (ϑ : ℝ) (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : ℝ :=
  fidOne (depolarized d ϑ) MixedCloning.Optimal.pure T

/-- `F_{R,all}(T)`, Equation (7.6): the worst all-particle purification fidelity. -/
def FRAll {d N M : ℕ} (ϑ : ℝ) (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) : ℝ :=
  fidAll (depolarized d ϑ) MixedCloning.Optimal.pure T

/-- `F_{θ,1}(T)`, Equation (7.8), for the universal NOT `Θσ = σ^⊥` on qubits. -/
def Ftheta1 {N M : ℕ} (T : Op (Word (Fin 2) M) → Op (Word (Fin 2) N)) : ℝ :=
  fidOne MixedCloning.Optimal.pure unot T

/-- `F_{θ,all}(T)`, Equation (7.9), for the universal NOT `Θσ = σ^⊥` on qubits. -/
def FthetaAll {N M : ℕ} (T : Op (Word (Fin 2) M) → Op (Word (Fin 2) N)) : ℝ :=
  fidAll MixedCloning.Optimal.pure unot T

/-- The optimal value `F_{c,1}(N, M) = sup_T F_{c,1}(T)` (Equation (7.10), the supremum over all
channels `T : B(H^{⊗M}) → B(H^{⊗N})`). -/
def optimalFc1 (d N M : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ T : Op (Word (Fin d) M) → Op (Word (Fin d) N), IsChannel T ∧ r = Fc1 T}

/-- The optimal value `F_{R,1}(N, M) = sup_T F_{R,1}(T)` (Equation (7.10), the supremum over all
channels `T : B(H^{⊗M}) → B(H^{⊗N})`), for the noise parameter `ϑ`. -/
def optimalFR1 (d N M : ℕ) (ϑ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ T : Op (Word (Fin d) M) → Op (Word (Fin d) N), IsChannel T ∧ r = FR1 ϑ T}

/-- The optimal value `F_{c,all}(N, M) = sup_T F_{c,all}(T)` (Equation (7.10), the supremum over
all channels `T : B(H^{⊗M}) → B(H^{⊗N})`). -/
def optimalFcAll (d N M : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ T : Op (Word (Fin d) M) → Op (Word (Fin d) N), IsChannel T ∧ r = FcAll T}

/-- The optimal value `F_{R,all}(N, M) = sup_T F_{R,all}(T)` (Equation (7.10), the supremum over
all channels `T : B(H^{⊗M}) → B(H^{⊗N})`), for the noise parameter `ϑ`. -/
def optimalFRAll (d N M : ℕ) (ϑ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ T : Op (Word (Fin d) M) → Op (Word (Fin d) N), IsChannel T ∧ r = FRAll ϑ T}

/-! ### The Werner cloner (7.41) -/

/-- The Schrödinger-picture Werner cloner (7.41),
`T̂*(ρ) = (d[N]/d[M]) S_M (ρ ⊗ 1) S_M`, for `N ≤ M`. -/
def wernerSchr (d N M : ℕ) (h : N ≤ M) (ρ : Op (Word (Fin d) N)) : Op (Word (Fin d) M) :=
  ((symDimension d N : ℂ) / (symDimension d M : ℂ)) •
    (symProjector (Fin d) M * tensorOne h ρ * symProjector (Fin d) M)

/-- The Werner cloner `T̂ : B(H^{⊗M}) → B(H_+^{⊗N})` in the Heisenberg picture: the dual of
`T̂*` of (7.41), `tr(T̂(A) ρ) = tr(A T̂*(ρ))`. -/
def wernerCloner (d N M : ℕ) (h : N ≤ M) : Op (Word (Fin d) M) → Op (Word (Fin d) N) :=
  heisenbergDual (wernerSchr d N M h)

end KeylQIT.Cloning


