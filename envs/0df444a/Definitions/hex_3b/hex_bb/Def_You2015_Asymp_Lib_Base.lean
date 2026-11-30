-- Prove2me | Definitions.hex_3b.hex_bb.Def_You2015_Asymp_Lib_Base
-- name    : You2015_Asymp_Lib_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:31:12.382451+00:00
-- url     : https://prove2.me/theorems/3bbb48d9-fd75-56f9-9332-33084cb84b51
-- title:
--   Support library for You et al. (2015): sampled hybrid SDE solutions
-- statement:
--   Support library for the almost-sure asymptotic stability proof of You, Liu, Lu, Mao and Qiu (2015). It packages a solution $x$ of the sampled-data hybrid SDE
--   $$dx(t)=\big(f(x(t),r(t),t)+u(x(\delta_t),r(t),t)\big)\,dt+g(x(t),r(t),t)\,dB(t),\qquad \delta_t=\lfloor t/\tau\rfloor\tau,$$
--   as a structure recording progressive measurability, path continuity, square integrability, the Itô-integral components and the integral equation. It also defines the drift $F(s)=f(x(s),r(s),s)+u(x(\delta_s),r(s),s)$, the continuous martingale part $M(t)=x(t)-x_0-\int_0^t F(s)\,ds$ (on the event of continuous, locally integrable paths), stopping times, the generator expression $LU$, dyadic grids $k T/2^n$, the count of mode changes along a grid, and the exit time $\inf\{t:\|x(t)\|\ge R\}\wedge T$.
--
--   **Formalization Note** Every declaration lives in the namespace `You2015.Asymp.Lib`.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Mathlib
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_de.hex_06.Def_You2015_Asymp_Assumptions
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace You2015.Asymp.Lib
open You2015.Shared
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
noncomputable def drift {P : Measure Ω} {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  f (x s ω) (S.r s ω) s + u (x (delta τ s) ω) (S.r s ω) s
structure IsSol {P : Measure Ω} {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop where
  prog : IsStronglyProgressive S.𝓕 x
  cont : ∀ᵐ ω ∂P, Continuous (fun t => x t ω)
  sq : ∀ t : ℝ≥0, ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P < ⊤
  ito : ∀ k, IsItoIntegral P S.𝓕 (fun t ω => S.w t ω k)
      (fun s ω => g (x s ω) (S.r s ω) s k) (J k)
  eq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ => drift S f u τ x s.toNNReal ω) (Set.Icc 0 (t : ℝ)) ∧
      x t ω = x₀ + (∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω) + ∑ k, J k t ω
theorem isSol_of_solves {P : Measure Ω} {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : SolvesSampledHybridSDE S f u g τ x₀ x) : ∃ J, IsSol S f u g τ x₀ x J := by
  obtain ⟨h1, h2, h3, J, h4, h5⟩ := hx
  exact ⟨J, h1, h2, h3, h4, h5⟩
def goodSet {P : Measure Ω} {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Set Ω :=
  {ω | Continuous (fun t => x t ω) ∧
    ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ => drift S f u τ x s.toNNReal ω) (Set.Icc 0 (t : ℝ))}
open Classical in
noncomputable def martC {P : Measure Ω} {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  if ω ∈ goodSet S f u τ x then
    x t ω - x₀ - ∫ s in Set.Icc (0 : ℝ) t, drift S f u τ x s.toNNReal ω
  else 0
def IsStop (𝓕 : Filtration ℝ≥0 mΩ) (σ : Ω → ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | σ ω ≤ t}
noncomputable def LUs {P : Measure Ω} {n m N : ℕ} {r₀ : Fin N} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (v : ℝ≥0) (ω : Ω) : ℝ :=
  Ut (x v ω) (S.r v ω) v + Ux (x v ω) (S.r v ω) v (drift S f u τ x v ω)
    + (1 / 2) * ∑ k, Uxx (x v ω) (S.r v ω) v (g (x v ω) (S.r v ω) v k) (g (x v ω) (S.r v ω) v k)
    + ∑ j, Γ (S.r v ω) j * U (x v ω) j v
noncomputable def grid (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / 2 ^ n
noncomputable def gridL (T : ℝ≥0) (n : ℕ) (v : ℝ≥0) : ℝ≥0 :=
  grid T n ⌊(v : ℝ) * 2 ^ n / T⌋₊
noncomputable def chg {N : ℕ} (r : ℝ≥0 → Ω → Fin N) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range (2 ^ n)).filter (fun k => r (grid T n (k + 1)) ω ≠ r (grid T n k) ω)).card
noncomputable def hitT {n : ℕ} (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (R T : ℝ≥0) (ω : Ω) :
    ℝ≥0 :=
  sInf ({t : ℝ≥0 | (R : ℝ) ≤ ‖x t ω‖} ∪ {T})
end You2015.Asymp.Lib


