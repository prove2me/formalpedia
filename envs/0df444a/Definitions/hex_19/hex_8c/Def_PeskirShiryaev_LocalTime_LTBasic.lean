-- Prove2me | Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
-- name    : PeskirShiryaev_LocalTime_LTBasic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:43:39.204847+00:00
-- url     : https://prove2.me/theorems/198c7187-44d8-4281-be25-a1c0c0bee69d
-- title:
--   Dyadic Riemann sums, clocks and stochastic integrals with covariation property
-- statement:
--   Shared vocabulary for a self-contained development of stochastic calculus (Itô, Tanaka and the local time-space formula) on top of the mission's `IncreasingClock` / `HasMartingaleIntegral` definitions.
--
--   1. **Dyadic grids.** For $n\in\mathbb N$ and $t\ge 0$ the grid points are $t^n_k=\min(k2^{-n},t)$, $k=0,\dots,N_n(t)$ with $N_n(t)=\lceil 2^n t\rceil$, and $\lfloor t\rfloor_n$ (`dyLeft`) is the left dyadic point $(\lceil 2^n t\rceil-1)2^{-n}$.
--   2. **Riemann sums.** `rsum n H M t` $=\sum_{k<N_n(t)} H_{t^n_k}\,(M_{t^n_{k+1}}-M_{t^n_k})$ and the weighted quadratic sum `wsum n g N t` $=\sum_{k<N_n(t)} g_{t^n_k}\,(N_{t^n_{k+1}}-N_{t^n_k})^2$.
--   3. **Clocks.** `clockOf` turns a pathwise continuous, nondecreasing process vanishing at $0$ into an `IncreasingClock`; from it we build the zero clock, sums `clockAdd` and nonnegative multiples `clockScale` of clocks, deterministic clocks `detClock`, and the integral clock `intClock K h` with value $t\mapsto\int_{(0,t]} h\,dK$ (set to $0$ on the paths where this is not a clock).
--   4. **`LocBddBy ℱ H K`**: $|H_t|\le K_t$ for a pathwise continuous adapted envelope $K$.
--   5. **`IsStochInt P ℱ M Q H J`**: $J=\int H\,dM$ in the sense of `HasMartingaleIntegral`, together with the Kunita–Watanabe covariation property: for every continuous local martingale $N$ with $MN-(C_1-C_2)$ a continuous local martingale for adapted clocks $C_1,C_2$ (with $H$ integrable against them), $JN-\left(\int H\,dC_1-\int H\,dC_2\right)$ is a continuous local martingale.
--   6. **`C12Above c F Ft Fx Fxx`**: $F,F_t,F_x,F_{xx}$ are jointly continuous on $\mathbb R_{\ge0}\times\mathbb R$ and are the time derivative and first/second space derivatives of $F$ strictly above the curve $c$.
--
--   These definitions are reused throughout the decomposition of the local time-space formula (Peskir 2005; Peskir–Shiryaev, *Optimal Stopping and Free-Boundary Problems*, Section 3.5).
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula, local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005).

import Definitions.hex_1c.hex_6f.Def_PeskirShiryaev_LocalTime_Diffusion

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT

variable {Ω : Type*}

noncomputable def gp (n : ℕ) (t : ℝ≥0) (k : ℕ) : ℝ≥0 := min ((k : ℝ≥0) / 2 ^ n) t

noncomputable def gN (n : ℕ) (t : ℝ≥0) : ℕ := ⌈(2 : ℝ≥0) ^ n * t⌉₊

noncomputable def dyLeft (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈(2 : ℝ≥0) ^ n * t⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n

noncomputable def rsum (n : ℕ) (H M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (gN n t), H (gp n t k) ω * (M (gp n t (k + 1)) ω - M (gp n t k) ω)

noncomputable def wsum (n : ℕ) (g N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (gN n t), g (gp n t k) ω * (N (gp n t (k + 1)) ω - N (gp n t k) ω) ^ 2

noncomputable def clockOf (A : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => A t ω))
    (hm : ∀ ω, Monotone (fun t => A t ω)) (h0 : ∀ ω, A 0 ω = 0) : IncreasingClock Ω where
  path ω :=
    { toFun := fun r => A r.toNNReal ω
      mono' := fun _ _ h => hm ω (Real.toNNReal_le_toNNReal h)
      right_continuous' := fun _ =>
        ((hc ω).comp continuous_real_toNNReal).continuousWithinAt }
  continuous ω := (hc ω).comp continuous_real_toNNReal
  zero_nonpos ω r hr := by
    change A (Real.toNNReal r) ω = 0
    rw [Real.toNNReal_of_nonpos hr, h0]

@[simp] lemma clockOf_value (A : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => A t ω))
    (hm : ∀ ω, Monotone (fun t => A t ω)) (h0 : ∀ ω, A 0 ω = 0) (t : ℝ≥0) (ω : Ω) :
    (clockOf A hc hm h0).value t ω = A t ω := by
  simp [clockOf, IncreasingClock.value]

lemma _root_.PeskirShiryaev.LocalTime.IncreasingClock.value_continuous (K : IncreasingClock Ω) (ω : Ω) :
    Continuous (fun t => K.value t ω) :=
  (K.continuous ω).comp NNReal.continuous_coe

lemma _root_.PeskirShiryaev.LocalTime.IncreasingClock.value_mono (K : IncreasingClock Ω) (ω : Ω) :
    Monotone (fun t => K.value t ω) :=
  fun _ _ h => (K.path ω).mono (by exact_mod_cast h)

lemma _root_.PeskirShiryaev.LocalTime.IncreasingClock.value_zero (K : IncreasingClock Ω) (ω : Ω) : K.value 0 ω = 0 :=
  K.zero_nonpos ω 0 le_rfl

noncomputable def zeroClock (Ω : Type*) : IncreasingClock Ω :=
  clockOf (fun _ _ => 0) (fun _ => continuous_const) (fun _ _ _ _ => le_rfl) (fun _ => rfl)

noncomputable def clockAdd (K₁ K₂ : IncreasingClock Ω) : IncreasingClock Ω :=
  clockOf (fun t ω => K₁.value t ω + K₂.value t ω)
    (fun ω => (K₁.value_continuous ω).add (K₂.value_continuous ω))
    (fun ω => (K₁.value_mono ω).add (K₂.value_mono ω))
    (fun ω => by simp [K₁.value_zero, K₂.value_zero])

noncomputable def clockScale (a : ℝ≥0) (K : IncreasingClock Ω) : IncreasingClock Ω :=
  clockOf (fun t ω => (a : ℝ) * K.value t ω)
    (fun ω => continuous_const.mul (K.value_continuous ω))
    (fun ω => (K.value_mono ω).const_mul a.2)
    (fun ω => by simp [K.value_zero])

noncomputable def detClock (Ω : Type*) (f : ℝ≥0 → ℝ) (hc : Continuous f) (hm : Monotone f)
    (h0 : f 0 = 0) : IncreasingClock Ω :=
  clockOf (fun t _ => f t) (fun _ => hc) (fun _ => hm) (fun _ => h0)

def IntClockGood (K : IncreasingClock Ω) (h : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  Continuous (fun t => clockIntegral K h t ω) ∧ Monotone (fun t => clockIntegral K h t ω) ∧
    clockIntegral K h 0 ω = 0

noncomputable def intClock (K : IncreasingClock Ω) (h : ℝ≥0 → Ω → ℝ) : IncreasingClock Ω := by
  classical
  exact clockOf (fun t ω => if IntClockGood K h ω then clockIntegral K h t ω else 0)
    (fun ω => by
      by_cases hω : IntClockGood K h ω
      · simp only [hω, if_true]; exact hω.1
      · simp only [hω, if_false]; exact continuous_const)
    (fun ω => by
      by_cases hω : IntClockGood K h ω
      · simp only [hω, if_true]; exact hω.2.1
      · simp only [hω, if_false]; exact fun _ _ _ => le_rfl)
    (fun ω => by
      by_cases hω : IntClockGood K h ω
      · simp only [hω, if_true]; exact hω.2.2
      · simp only [hω, if_false])

def LocBddBy {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (H K : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ ω, Continuous (fun t => K t ω)) ∧ Adapted ℱ K ∧ ∀ t ω, |H t ω| ≤ K t ω

def IsStochInt {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (Q : IncreasingClock Ω) (H J : ℝ≥0 → Ω → ℝ) : Prop :=
  HasMartingaleIntegral P ℱ M Q H J ∧
  ∀ (N : ℝ≥0 → Ω → ℝ) (C₁ C₂ : IncreasingClock Ω),
    ContinuousLocalMartingale P ℱ N → Adapted ℱ C₁.value → Adapted ℱ C₂.value →
    ContinuousLocalMartingale P ℱ
      (fun t ω => M t ω * N t ω - (C₁.value t ω - C₂.value t ω)) →
    ClockIntegrable P C₁ H → ClockIntegrable P C₂ H →
    ContinuousLocalMartingale P ℱ
      (fun t ω => J t ω * N t ω - (clockIntegral C₁ H t ω - clockIntegral C₂ H t ω))

def C12Above (c : ℝ≥0 → ℝ) (F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ) : Prop :=
  Continuous (fun z : ℝ≥0 × ℝ => F z.1 z.2) ∧ Continuous (fun z : ℝ≥0 × ℝ => Ft z.1 z.2) ∧
  Continuous (fun z : ℝ≥0 × ℝ => Fx z.1 z.2) ∧ Continuous (fun z : ℝ≥0 × ℝ => Fxx z.1 z.2) ∧
  (∀ t x, c t < x → HasDerivWithinAt (fun r : ℝ => F r.toNNReal x) (Ft t x) (Set.Ici 0) (t : ℝ)) ∧
  (∀ t x, c t < x → HasDerivAt (F t) (Fx t x) x) ∧
  (∀ t x, c t < x → HasDerivAt (Fx t) (Fxx t x) x)

end PeskirShiryaev.LocalTime.LT


