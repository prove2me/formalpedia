-- Prove2me | Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
-- name    : Peng1990_SMP_Calc
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:47:46.902283+00:00
-- url     : https://prove2.me/theorems/289405d5-3253-58a8-9ad3-a5dcbac3ced1
-- title:
--   Auxiliary notions for the proof of Peng's maximum principle: $L^m_{\mathcal F}$, Itô semimartingales, spike variations, variational data
-- statement:
--   Auxiliary notions for the formal proof of Peng's stochastic maximum principle (built on the mission definitions `Peng1990_SMP_Stochastic`, `Peng1990_SMP_ControlProblem`, `Peng1990_SMP_Adjoint`). Throughout, $(\mathcal F^t)$ is a filtration, $P$ a probability measure, $T>0$ the horizon and $B$ a $d$-dimensional Wiener process.
--
--   1. `LmF 𝓕 P T m φ`: $\varphi$ is progressively measurable and $E\int_0^T|\varphi(s)|^m\,ds<\infty$ (for $m=2$ this is $L^2_{\mathcal F}(0,T)$). `AllLmF`: this holds for every $m$.
--   2. `MomBdd P T m x`: $\sup_{t\le T}E|x(t)|^m<\infty$; `AllMom`: for every $m$.
--   3. `IsSemimart 𝓕 P T B X X0 a γ`: $X$ is progressive and for each $t\le T$, almost surely,
--   $$X(t)=X_0+\int_0^t a(s)\,ds+\sum_{j=1}^d\int_0^t\gamma_j(s)\,dB^j(s),$$
--   with $X_0\in L^2$, $a,\gamma_j\in L^2_{\mathcal F}$, the stochastic integrals in the sense of `IsItoIntegral`.
--   4. `LipCoeff 𝓕 P T b L`: an SDE coefficient $b(s,\omega,x)$, progressive in $(s,\omega)$ for each $x$, $L$-Lipschitz in $x$, with $b(\cdot,\cdot,0)$ in every $L^m_{\mathcal F}$.
--   5. `perturb u D τ ε v0`: the spike variation on a progressive set $D\subseteq[0,\infty)\times\Omega$: the control equals $v_0$ at $(s,\omega)$ when $\tau\le s\le\tau+\varepsilon$ and $(s,\omega)\in D$, and $u(s,\omega)$ otherwise. `ProgSet 𝓕 D`: the indicator of $D$ is progressive.
--   6. `deltaH cp x u v p K P` $=H(x,v,p,K)-H(x,u,p,K)+\tfrac12\sum_j(\sigma^j(x,v)-\sigma^j(x,u))^{*}P(\sigma^j(x,v)-\sigma^j(x,u))$.
--   7. `costLin`: the second-order cost expansion on the left side of (11) in Lemma 2 of the paper.
--   8. `VarData`: the conclusions of Lemma 1 for a family of spike variations, i.e. trajectories $x^\varepsilon$, first and second variations $y_1^\varepsilon,y_2^\varepsilon$ solving (5), (6), the bounds $E|y_1|^{2m}\le C\varepsilon^m$, $E|y_2|^{2m}\le C\varepsilon^{2m}$, $E|x^\varepsilon-y|^{2m}\le C\varepsilon^m$, and $\sup_tE|x^\varepsilon-y-y_1-y_2|^2=o(\varepsilon^2)$.
--   9. `momC k` $=2k^2+2$, the constant in the fixed-time moment inequality for Itô integrals.
--
--   These definitions are used only to state intermediate results of the proof.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054, Section 2 (Lemmas 1-2, eqs. (5),(6),(11),(18))

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_ae.hex_92.Def_Peng1990_SMP_ControlProblem
import Definitions.hex_be.hex_e8.Def_Peng1990_SMP_Adjoint

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def LmF {E : Type*} [NormedAddCommGroup E] (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (m : ℕ) (φ : ℝ≥0 → Ω → E) : Prop :=
  IsStronglyProgressive 𝓕 φ ∧
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖φ s.toNNReal ω‖ₑ ^ m ∂volume ∂P < ⊤

def MomBdd {E : Type*} [NormedAddCommGroup E] (P : Measure Ω) (T : ℝ≥0) (m : ℕ)
    (x : ℝ≥0 → Ω → E) : Prop :=
  (⨆ t ≤ T, ∫⁻ ω, ‖x t ω‖ₑ ^ m ∂P) < ⊤

def AllMom {E : Type*} [NormedAddCommGroup E] (P : Measure Ω) (T : ℝ≥0)
    (x : ℝ≥0 → Ω → E) : Prop :=
  ∀ m : ℕ, MomBdd P T m x

def AllLmF {E : Type*} [NormedAddCommGroup E] (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (φ : ℝ≥0 → Ω → E) : Prop :=
  ∀ m : ℕ, LmF 𝓕 P T m φ

def IsSemimart {d : ℕ} (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (X : ℝ≥0 → Ω → ℝ) (X0 : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ)
    (γ : Fin d → ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyProgressive 𝓕 X ∧ MemLp X0 2 P ∧ L2F 𝓕 P T a ∧ (∀ j, L2F 𝓕 P T (γ j)) ∧
    ∃ J : Fin d → ℝ≥0 → Ω → ℝ,
      (∀ j, IsItoIntegral 𝓕 P T (fun s ω => B s ω j) (γ j) (J j)) ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P,
        X t ω = X0 ω + (∫ s in Set.Icc (0 : ℝ) t, a s.toNNReal ω) + ∑ j, J j t ω

def momC (k : ℕ) : ℝ := 2 * (k : ℝ) ^ 2 + 2

noncomputable def perturb {k : ℕ} (u : ℝ≥0 → Ω → Fin k → ℝ) (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0)
    (ε : ℝ) (v0 : Fin k → ℝ) : ℝ≥0 → Ω → Fin k → ℝ :=
  open Classical in fun s ω => if τ ≤ s ∧ (s : ℝ) ≤ τ + ε ∧ (s, ω) ∈ D then v0 else u s ω

end Peng1990.SMP

namespace Peng1990.SMP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

structure LipCoeff {ι : Type*} [Fintype ι] (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (b : ℝ≥0 → Ω → (ι → ℝ) → (ι → ℝ)) (L : ℝ) : Prop where
  prog : ∀ x, IsStronglyProgressive 𝓕 (fun s ω => b s ω x)
  lip : ∀ s ω x x', ‖b s ω x - b s ω x'‖ ≤ L * ‖x - x'‖
  zero : AllLmF 𝓕 P T (fun s ω => b s ω 0)

variable {n k d : ℕ}

noncomputable def deltaH (cp : ControlProblem n k d) (x : Fin n → ℝ) (u v : Fin k → ℝ)
    (p : Fin n → ℝ) (K : Fin d → Fin n → ℝ) (Pm : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ham cp x v p K - ham cp x u p K
    + (1 / 2 : ℝ) * ∑ j, (cp.σ j x v - cp.σ j x u) ⬝ᵥ (Pm *ᵥ (cp.σ j x v - cp.σ j x u))

noncomputable def costLin (cp : ControlProblem n k d) (P : Measure Ω)
    (y : ℝ≥0 → Ω → Fin n → ℝ) (u uε : ℝ≥0 → Ω → Fin k → ℝ)
    (y1 y2 : ℝ≥0 → Ω → Fin n → ℝ) : ℝ :=
  (∫ ω, ∫ t in Set.Icc (0 : ℝ) cp.T,
      ((cp.l (y t.toNNReal ω) (uε t.toNNReal ω) - cp.l (y t.toNNReal ω) (u t.toNNReal ω))
        + lX cp (y t.toNNReal ω) (u t.toNNReal ω) ⬝ᵥ (y1 t.toNNReal ω + y2 t.toNNReal ω)
        + (1 / 2 : ℝ) * d2 (fun x => cp.l x (u t.toNNReal ω)) (y t.toNNReal ω) (y1 t.toNNReal ω))
      ∂volume ∂P)
  + ∫ ω, (grad cp.h (y cp.T ω) ⬝ᵥ (y1 cp.T ω + y2 cp.T ω)
      + (1 / 2 : ℝ) * d2 cp.h (y cp.T ω) (y1 cp.T ω)) ∂P

structure VarData (cp : ControlProblem n k d) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (y : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin k → ℝ)
    (D : Set (ℝ≥0 × Ω)) (τ : ℝ≥0) (v0 : Fin k → ℝ)
    (xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ) : Prop where
  state : ∀ ε > 0, SolvesState cp 𝓕 P B (perturb u D τ ε v0) (xε ε)
  first : ∀ ε > 0, SolvesFirstVariation cp 𝓕 P B y u (perturb u D τ ε v0) (y1 ε)
  second : ∀ ε > 0, SolvesSecondVariation cp 𝓕 P B y u (perturb u D τ ε v0) (y1 ε) (y2 ε)
  mom1 : ∀ ε > 0, AllMom P cp.T (y1 ε)
  mom2 : ∀ ε > 0, AllMom P cp.T (y2 ε)
  momx : ∀ ε > 0, AllMom P cp.T (xε ε)
  bd : ∀ m : ℕ, ∃ C : ℝ, ∀ ε > 0, ε ≤ 1 → ∀ t ≤ cp.T,
      ∫ ω, ‖y1 ε t ω‖ ^ (2 * m) ∂P ≤ C * ε ^ m ∧
      ∫ ω, ‖y2 ε t ω‖ ^ (2 * m) ∂P ≤ C * ε ^ (2 * m) ∧
      ∫ ω, ‖xε ε t ω - y t ω‖ ^ (2 * m) ∂P ≤ C * ε ^ m
  rem : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ≤ cp.T,
      ∫ ω, ‖xε ε t ω - y t ω - y1 ε t ω - y2 ε t ω‖ ^ 2 ∂P ≤ δ * ε ^ 2

def ProgSet (𝓕 : Filtration ℝ≥0 mΩ) (D : Set (ℝ≥0 × Ω)) : Prop :=
  IsStronglyProgressive 𝓕 (fun s ω => D.indicator (fun _ => (1 : ℝ)) (s, ω))

end Peng1990.SMP
end


