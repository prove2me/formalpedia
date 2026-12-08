-- Prove2me | Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic
-- name    : TakeokaWildeNoise_Bosonic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:09.392062+00:00
-- url     : https://prove2.me/theorems/364d43f7-b589-5a03-89f0-5c598b993378
-- title:
--   Thermal states $\theta(N)$, thermal channels $\mathcal L_{\eta,N}$, amplifier channels $\mathcal A_{G,N}$, the two-mode squeezed vacuum (25) and the probe outputs
-- statement:
--   One mode is the Fock space $\ell^2(\mathbb N)$, two modes $\ell^2(\mathbb N\times\mathbb N)$; there is no photon-number cutoff.
--
--   1. $\theta(N)=\frac1{N+1}\sum_{n\ge0}\big(\frac N{N+1}\big)^n|n\rangle\langle n|$ (Eq. (5)); $g(x,y)=(x+1)\log(y+1)-x\log y$ (Eq. (29)).
--   2. The **beam splitter** $U$ of transmissivity $\eta$ is the two-mode unitary with Heisenberg relations (3)-(4), $U^\dagger aU=\sqrt\eta a+\sqrt{1-\eta}e$, $U^\dagger eU=-\sqrt{1-\eta}a+\sqrt\eta e$. Equivalently $Ua^\dagger U^\dagger=\sqrt\eta a^\dagger-\sqrt{1-\eta}e^\dagger$, $Ue^\dagger U^\dagger=\sqrt{1-\eta}a^\dagger+\sqrt\eta e^\dagger$, $U|0,0\rangle=|0,0\rangle$, so $U|j,k\rangle=(Ua^\dagger U^\dagger)^j(Ue^\dagger U^\dagger)^k|0,0\rangle/\sqrt{j!k!}$.
--   3. The **two-mode squeezer** of gain $G$ has relations (6)-(7), $U^\dagger aU=\sqrt Ga+\sqrt{G-1}e^\dagger$, $U^\dagger e^\dagger U=\sqrt{G-1}a+\sqrt Ge^\dagger$; equivalently $Ua^\dagger U^\dagger=\sqrt Ga^\dagger-\sqrt{G-1}e$, $Ue^\dagger U^\dagger=-\sqrt{G-1}a+\sqrt Ge^\dagger$, and $U|0,0\rangle=\sum_nG^{-1/2}((G-1)/G)^{n/2}|n,n\rangle$.
--   4. $\mathcal L_{\eta,N}(L)=\operatorname{Tr}_{E'}\{U_{\rm BS}(L\otimes\theta(N))U_{\rm BS}^\dagger\}$ and $\mathcal A_{G,N}(L)=\operatorname{Tr}_{E'}\{U_{\rm TMS}(L\otimes\theta(N))U_{\rm TMS}^\dagger\}$ (Eq. (2)).
--   5. $|\psi_{\rm TMS}(N_S)\rangle_{RA}=\frac1{\sqrt{N_S+1}}\sum_n\big(\frac{N_S}{N_S+1}\big)^{n/2}|n\rangle_R|n\rangle_A$ (Eq. (25)).
--   6. The single-copy outputs $\sigma_{N_B}=(\mathrm{id}_R\otimes\mathcal L_{\eta,N_B})(|\psi_{\rm TMS}\rangle\langle\psi_{\rm TMS}|)$ and $\tau_{N_B}=(\mathrm{id}_R\otimes\mathcal A_{G,N_B})(|\psi_{\rm TMS}\rangle\langle\psi_{\rm TMS}|)$ on $R\otimes B$; the paper's (26) is the $M$-fold tensor power of $\sigma_{N_B}$.
--
--   **Formalization Note** The unitaries are Fock matrices built from the inverted Heisenberg relations; the global phase of $U$ (fixed by the choice of $U|0,0\rangle$) does not affect the channel.
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, pp. 2-3 (Eqs. (3)-(7)), p. 5 (Eqs. (25), (26), (29))

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators

/-!
# Thermal states, thermal and amplifier channels, the two-mode squeezed vacuum probe

Takeoka and Wilde, arXiv:1611.09165v1, pp. 2-3 (Eqs. (3)-(7)), p. 5 (Eqs. (25), (26), (29)).

One bosonic mode is the Fock space `ℓ²(ℕ)` (number basis `|n⟩`), two modes `ℓ²(ℕ × ℕ)`;
operators are Fock coefficient arrays, with no photon-number cutoff.

* `thermal N = θ(N) = ∑ₙ Nⁿ/(N+1)ⁿ⁺¹ |n⟩⟨n|` (Eq. (5)); `θ(0) = |0⟩⟨0|`.
* `cr1, an1, cr2, an2`: the creation/annihilation operators `a₁†, a₁, a₂†, a₂` of the two modes,
  acting on Fock coefficient functions `v : ℕ × ℕ → ℂ`:
  `(a†v)(m) = √m v(m−1)`, `(av)(m) = √(m+1) v(m+1)`.
* `bogoliubovMatrix Â Ê χ`: the Fock matrix of the two-mode unitary `U` with `U|0,0⟩ = χ`,
  `U a₁† U† = Â`, `U a₂† U† = Ê`, i.e. `U|j,k⟩ = Â^j Ê^k χ / √(j! k!)`.
* `beamSplitter η`: the unitary `U_{AE→BE'}` of the thermal channel, defined by the Heisenberg
  relations (3)-(4) `U† a U = √η a + √(1−η) e`, `U† e U = −√(1−η) a + √η e` (mode 1 = `a`/`b`,
  mode 2 = `e`/`e'`). Inverting the orthogonal transformation gives
  `U a† U† = √η a† − √(1−η) e†`, `U e† U† = √(1−η) a† + √η e†`, and `U|0,0⟩ = |0,0⟩`.
* `twoModeSqueezer G`: the unitary of the amplifier channel, defined by (6)-(7)
  `U† a U = √G a + √(G−1) e†`, `U† e† U = √(G−1) a + √G e†`. Inverting
  (determinant `G − (G−1) = 1`) gives `U a† U† = √G a† − √(G−1) e`,
  `U e† U† = −√(G−1) a + √G e†`; `U|0,0⟩` is the vector annihilated by `U a U†` and `U e U†`,
  `∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩` (phase fixed positive; the channel does not depend on it).
* `envChannelMat U θ L = Tr_{E'}{U(L ⊗ θ)U†}` (Eq. (2)) for these two-mode Fock matrices.
* `lossChannel η N = L_{η,N}` (thermal channel) and `ampChannel G N = A_{G,N}` (amplifier).
* `tmsvVec N_S = |ψ_TMS(N_S)⟩_{RA} = (N_S+1)^{−1/2} ∑ₙ (N_S/(N_S+1))^{n/2}|n⟩_R|n⟩_A` (25) and
  `tmsv N_S` its projector.
* `sigmaOut η N_B N_S = (id_R ⊗ L_{η,N_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|_{RA})` and
  `tauOut G N_B N_S = (id_R ⊗ A_{G,N_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|_{RA})`: the single-copy
  output states on `R ⊗ B` (`ℓ²(ℕ × ℕ)`, first factor `R`, second `B`); the paper's (26) is
  their `M`-fold tensor power.
* `gfun x y = g(x, y) = (x+1) log(y+1) − x log y` (Eq. (29)).
-/

noncomputable section

open scoped ENNReal ComplexConjugate
open QAlgorithms.Papers.Independent.Dependency50.P33 (productCoeff)
open QAlgorithms.Papers.Independent.Frontier18.P01 (traceSecond)

namespace TakeokaWildeNoise

attribute [local instance] Classical.propDecidable

/-- The thermal state of mean photon number `N` (Eq. (5)):
`θ(N) = (N+1)⁻¹ ∑ₙ (N/(N+1))ⁿ |n⟩⟨n|`. -/
def thermal (N : ℝ) : Matrix ℕ ℕ ℂ :=
  fun m n => if m = n then ((N ^ m / (N + 1) ^ (m + 1) : ℝ) : ℂ) else 0

/-- `g(x, y) = (x+1) log(y+1) − x log y` (Eq. (29), natural logarithm). -/
def gfun (x y : ℝ) : ℝ := (x + 1) * Real.log (y + 1) - x * Real.log y

/-- Fock coefficient functions of two modes. -/
abbrev Vec2 := ℕ × ℕ → ℂ

/-- `a₁†` on mode 1: `(a₁†v)(m, n) = √m v(m−1, n)`. -/
def cr1 (v : Vec2) : Vec2 := fun p => if p.1 = 0 then 0 else (Real.sqrt p.1 : ℂ) * v (p.1 - 1, p.2)

/-- `a₁` on mode 1: `(a₁v)(m, n) = √(m+1) v(m+1, n)`. -/
def an1 (v : Vec2) : Vec2 := fun p => (Real.sqrt (p.1 + 1) : ℂ) * v (p.1 + 1, p.2)

/-- `a₂†` on mode 2: `(a₂†v)(m, n) = √n v(m, n−1)`. -/
def cr2 (v : Vec2) : Vec2 := fun p => if p.2 = 0 then 0 else (Real.sqrt p.2 : ℂ) * v (p.1, p.2 - 1)

/-- `a₂` on mode 2: `(a₂v)(m, n) = √(n+1) v(m, n+1)`. -/
def an2 (v : Vec2) : Vec2 := fun p => (Real.sqrt (p.2 + 1) : ℂ) * v (p.1, p.2 + 1)

/-- Fock matrix of the two-mode unitary `U` with `U|0,0⟩ = χ`, `U a₁† U† = Â`, `U a₂† U† = Ê`:
`⟨p|U|j,k⟩ = (Â^j Ê^k χ)(p) / √(j! k!)`. -/
def bogoliubovMatrix (Acr Ecr : Vec2 → Vec2) (χ : Vec2) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  fun p q => (Acr^[q.1] (Ecr^[q.2] χ)) p /
    (Real.sqrt ((q.1.factorial : ℝ) * (q.2.factorial : ℝ)) : ℂ)

/-- The two-mode vacuum `|0,0⟩`. -/
def vac2 : Vec2 := fun p => if p = (0, 0) then 1 else 0

/-- The beam-splitter unitary of transmissivity `η` (Heisenberg relations (3)-(4)). -/
def beamSplitter (η : ℝ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  bogoliubovMatrix
    (fun v => (Real.sqrt η : ℂ) • cr1 v - (Real.sqrt (1 - η) : ℂ) • cr2 v)
    (fun v => (Real.sqrt (1 - η) : ℂ) • cr1 v + (Real.sqrt η : ℂ) • cr2 v)
    vac2

/-- `U|0,0⟩ = ∑ₙ G^{−1/2} ((G−1)/G)^{n/2} |n,n⟩` for the two-mode squeezer of gain `G`. -/
def squeezedVac (G : ℝ) : Vec2 :=
  fun p => if p.1 = p.2 then ((Real.sqrt (((G - 1) / G) ^ p.1) / Real.sqrt G : ℝ) : ℂ) else 0

/-- The two-mode-squeezer unitary of gain `G` (Heisenberg relations (6)-(7)). -/
def twoModeSqueezer (G : ℝ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  bogoliubovMatrix
    (fun v => (Real.sqrt G : ℂ) • cr1 v - (Real.sqrt (G - 1) : ℂ) • an2 v)
    (fun v => -((Real.sqrt (G - 1) : ℂ) • an1 v) + (Real.sqrt G : ℂ) • cr2 v)
    (squeezedVac G)

/-- The environment-parametrized single-mode channel (Eq. (2)) of a two-mode Fock unitary `U`
(mode 1 = system, mode 2 = environment) and environment state `θ`:
`L ↦ Tr_{E'}{U (L ⊗ θ) U†}`. -/
def envChannelMat (U : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ) (θ : Matrix ℕ ℕ ℂ) (L : Matrix ℕ ℕ ℂ) :
    Matrix ℕ ℕ ℂ :=
  traceSecond (matConj U (productCoeff L θ))

/-- The thermal channel `L_{η,N}` (transmissivity `η`, excess noise `N`; pp. 2-3). -/
def lossChannel (η N : ℝ) : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ :=
  envChannelMat (beamSplitter η) (thermal N)

/-- The amplifier channel `A_{G,N}` (gain `G`, excess noise `N`; p. 3). -/
def ampChannel (G N : ℝ) : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ :=
  envChannelMat (twoModeSqueezer G) (thermal N)

/-- The two-mode squeezed vacuum `|ψ_TMS(N_S)⟩_{RA}` (Eq. (25)), first factor `R`. -/
def tmsvVec (NS : ℝ) : Vec2 :=
  fun p => if p.1 = p.2 then
    ((Real.sqrt ((NS / (NS + 1)) ^ p.1) / Real.sqrt (NS + 1) : ℝ) : ℂ) else 0

/-- The projector `|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|_{RA}`. -/
def tmsv (NS : ℝ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  fun p q => tmsvVec NS p * conj (tmsvVec NS q)

/-- The single-copy thermal-channel output `σ_{N_B} = (id_R ⊗ L_{η,N_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)`
(Eq. (26) with `M = 1`), on `R ⊗ B`. -/
def sigmaOut (η NB NS : ℝ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  applySecond (lossChannel η NB) (tmsv NS)

/-- The single-copy amplifier output `τ_{N_B} = (id_R ⊗ A_{G,N_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)`
(p. 6, with `M = 1`), on `R ⊗ B`. -/
def tauOut (G NB NS : ℝ) : Matrix (ℕ × ℕ) (ℕ × ℕ) ℂ :=
  applySecond (ampChannel G NB) (tmsv NS)

end TakeokaWildeNoise


