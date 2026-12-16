-- Prove2me | Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:21:52.275116+00:00
-- url     : https://prove2.me/theorems/13737809-dce2-5735-bef2-e80ce013e5d2
-- title:
--   Moving-frame heat operators and source terms
-- statement:
--   Let $H_t$ denote the damped whole-line heat operator and let $H_t^*$ denote its realization on bounded uniformly continuous functions, with the unshifted operator equal to the identity for $t\leq 0$. The moving damped flow, the undamped drift flow, and its spatial derivative kernel are defined by
--   $$
--   \begin{aligned}
--   H_{c,t}f(x)&=(H_tf)(x+ct),\\
--   S_{d,t}f(x)&=e^t(H_tf)(x+dt),\\
--   S^{(1)}_{d,t}f(x)&=e^t(\partial_x H_tf)(x+dt).
--   \end{aligned}
--   $$
--   The moving damped realization uses $H_t^*$ at $x+ct$, and the undamped realization uses $e^tH_t^*$ at $x+dt$. Auxiliary identities give the initial value at $t=0$, agreement of the damped realizations for $t>0$, and the equivalent translation $f(y+ct)$ of the convolution input. For $t>0$, $|s-t|<t/2$, and $w\in\mathbb R$, the Gaussian kernel satisfies $|K_s(w)|\leq (2\pi t)^{-1/2}e^{-w^2/(12t)}$. The translated integrand is $e^{-s}K_s(x-y)f(y+cs)$. For $s>0$ and everywhere differentiable $f$, its pointwise time derivative is
--   $$
--   e^{-s}\bigl[K_s''(x-y)f(y+cs)+cK_s(x-y)f'(y+cs)-K_s(x-y)f(y+cs)\bigr].
--   $$
--   For bounded $C^1$ data with bounded first derivative, the moving damped flow has positive-time generator $\partial_{xx}+c\partial_x-I$. The definitions also translate the trajectory flux and shifted reaction by $x\mapsto x+cs$ for $M,T\geq 0$, and give the moving-frame mild path on $[0,T]$, extended outside that interval, under the strict contraction bound. For a wave with profiles $U,V$, they define the flux $U^mV'$ and the shifted source $-\chi(U^mV')'+R_{\mathrm{sh}}(U)$, where the shifted reaction includes the additional term $U$.
--
--   These objects place the evolution and wave sources in moving coordinates for mild restart identities, with the added population term compensating for the negative identity in the damped generator.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRestart.lean, lines 30-1258, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f2.hex_06.Def_Chemotaxis_Paper1_WholeLineCauchyNegativePDE
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Root-compatible moving-frame version of the Cauchy modified heat
operator.  We do not import the older `PaperOne` mild-map hierarchy, whose
legacy declarations collide with the live Paper 1 root closure. -/
def wholeLineCauchyMovingHeatOp
    (c t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wholeLineCauchyHeatOp t f (x + c * t)
/-- Pointwise moving-frame modified heat flow, totalized at nonpositive time
by the identity on the BUC phase space.  This is the endpoint-correct path
used in the stationary mild formula. -/
def wholeLineCauchyMovingHeatBUCTotalVal
    (c t : ℝ) (f : WholeLineBUC) (x : ℝ) : ℝ :=
  (wholeLineCauchyHeatBUCTotal t f).1 (x + c * t)
@[simp] theorem wholeLineCauchyMovingHeatBUCTotalVal_zero
    (c : ℝ) (f : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyMovingHeatBUCTotalVal c 0 f x = f.1 x := by
  simp [wholeLineCauchyMovingHeatBUCTotalVal]
theorem wholeLineCauchyMovingHeatBUCTotalVal_of_pos
    {c t : ℝ} (ht : 0 < t) (f : WholeLineBUC) (x : ℝ) :
    wholeLineCauchyMovingHeatBUCTotalVal c t f x =
      wholeLineCauchyMovingHeatOp c t f.1 x := by
  simp [wholeLineCauchyMovingHeatBUCTotalVal, wholeLineCauchyHeatBUCTotal,
    wholeLineCauchyMovingHeatOp, ht, wholeLineCauchyHeatBUC_apply]
/-- Moving the observation point in the Gaussian convolution is the same as
translating the input in the opposite integration variable. -/
theorem wholeLineCauchyMovingHeatOp_eq_heatOp_translated_input
    (c t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyMovingHeatOp c t f x =
      wholeLineCauchyHeatOp t (fun y => f (y + c * t)) x := by
  unfold wholeLineCauchyMovingHeatOp wholeLineCauchyHeatOp modifiedSemigroup
    heatSemigroup
  congr 1
  let g : ℝ → ℝ := fun y => heatKernel t (x + c * t - y) * f y
  have hshift := integral_add_right_eq_self (μ := volume) g (c * t)
  rw [show (∫ y : ℝ, heatKernel t (x + c * t - y) * f y) = ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  congr 2
  ring
/-- A Gaussian majorant for the heat kernel on a compact positive-time
neighborhood.  It is deliberately weakened to the same Gaussian used for the
Hessian majorant in `WholeLineConvolutionDifferentiation`. -/
lemma abs_heatKernel_local_time_le {t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Metric.ball t (t / 2)) (w : ℝ) :
    |heatKernel s w| ≤
      (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-(1 / (12 * t)) * w ^ 2) := by
  have hdist := Metric.mem_ball.mp hs
  rw [Real.dist_eq] at hdist
  have hlow : t / 2 < s := by
    have hlt := (abs_lt.mp hdist).1
    linarith
  have hup : s < 3 * t / 2 := by
    have hlt := (abs_lt.mp hdist).2
    linarith
  have hspos : 0 < s := by linarith
  rw [abs_of_nonneg (heatKernel_nonneg hspos w)]
  unfold heatKernel
  have hsqrt_le :
      Real.sqrt (2 * Real.pi * t) ≤ Real.sqrt (4 * Real.pi * s) := by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * t) := by positivity
  have hcoeff :
      1 / Real.sqrt (4 * Real.pi * s) ≤
        1 / Real.sqrt (2 * Real.pi * t) :=
    one_div_le_one_div_of_le hsqrt_pos hsqrt_le
  have hden : 4 * s ≤ 12 * t := by linarith
  have hden_pos : 0 < 4 * s := by positivity
  have hinv : 1 / (12 * t) ≤ 1 / (4 * s) :=
    one_div_le_one_div_of_le hden_pos hden
  have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg w)
  have hexp :
      Real.exp (-w ^ 2 / (4 * s)) ≤
        Real.exp (-(1 / (12 * t)) * w ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hneg := neg_le_neg hmul
    exact le_of_eq_of_le (by ring) (le_of_le_of_eq hneg (by ring))
  exact mul_le_mul hcoeff hexp (Real.exp_nonneg _) (by positivity)
/-- The integrand used after translating the moving observation point onto
the input. -/
 def movingFrameHeatTranslatedIntegrand
    (c x : ℝ) (f : ℝ → ℝ) (s y : ℝ) : ℝ :=
  Real.exp (-s) * heatKernel s (x - y) * f (y + c * s)
/-- Its pointwise time derivative. -/
 def movingFrameHeatTranslatedIntegrandDeriv
    (c x : ℝ) (f : ℝ → ℝ) (s y : ℝ) : ℝ :=
  Real.exp (-s) *
    (deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q) (x - y) *
        f (y + c * s) +
      heatKernel s (x - y) * (c * deriv f (y + c * s)) -
      heatKernel s (x - y) * f (y + c * s))
/-- Direct pointwise differentiation of the translated moving-frame kernel.
No two-variable chain-rule package is assumed. -/
 theorem movingFrameHeatTranslatedIntegrand_hasDerivAt
    {c x s y : ℝ} {f : ℝ → ℝ} (hs : 0 < s)
    (hf : ∀ q, HasDerivAt f (deriv f q) q) :
    HasDerivAt
      (fun r => movingFrameHeatTranslatedIntegrand c x f r y)
      (movingFrameHeatTranslatedIntegrandDeriv c x f s y) s := by
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-s)) s := by
    refine ((hasDerivAt_neg s).exp).congr_deriv ?_
    ring
  have hker := heatKernel_time_hasDerivAt hs (x - y)
  have hinner : HasDerivAt (fun r : ℝ => y + c * r) c s := by
    have hc : HasDerivAt (fun r : ℝ => c * r) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    refine ((hasDerivAt_const s y).add hc).congr_deriv ?_
    ring
  have hdata := (hf (y + c * s)).comp s hinner
  have hmain := (hexp.mul hker).mul hdata
  refine hmain.congr_deriv ?_
  unfold movingFrameHeatTranslatedIntegrandDeriv
  simp only [Function.comp_apply, Pi.mul_apply]
  ring
/-- Direct positive-time generator theorem for the moving-frame modified heat
operator on bounded `C1` data.  This discharges the conditional chain-rule
frontier in `WholeLineMovingFrameGenerator` for the regularity class used by
the traveling wave. -/
theorem wholeLineCauchyMovingHeatOp_time_hasDerivAt_of_bounded_C1
    {c : ℝ} {f : ℝ → ℝ} {t x M D : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ y, |f y| ≤ M)
    (hfd : ∀ y, |deriv f y| ≤ D)
    (hfderiv : ∀ y, HasDerivAt f (deriv f y) y)
    (hfdcont : Continuous (deriv f)) :
    HasDerivAt (fun s : ℝ => wholeLineCauchyMovingHeatOp c s f x)
      (wholeLineCauchyHeatHessOp t f (x + c * t) +
        c * wholeLineCauchyHeatOp t (deriv f) (x + c * t) -
        wholeLineCauchyHeatOp t f (x + c * t)) t := by
  let F : ℝ → ℝ → ℝ := movingFrameHeatTranslatedIntegrand c x f
  let F' : ℝ → ℝ → ℝ := movingFrameHeatTranslatedIntegrandDeriv c x f
  let Ch : ℝ := 5 * ((1 / t) * (1 / Real.sqrt (2 * Real.pi * t)))
  let Ck : ℝ := 1 / Real.sqrt (2 * Real.pi * t)
  let C : ℝ := Ch * M + Ck * (|c| * D + M)
  let bound : ℝ → ℝ := fun y =>
    C * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2)
  have hfcont : Continuous f :=
    continuous_iff_continuousAt.2 (fun y => (hfderiv y).continuousAt)
  have hsball : Metric.ball t (t / 2) ∈ 𝓝 t :=
    Metric.ball_mem_nhds t (half_pos ht)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hspos
    change AEStronglyMeasurable
      (fun y : ℝ => Real.exp (-s) * heatKernel s (x - y) * f (y + c * s)) volume
    apply Continuous.aestronglyMeasurable
    unfold heatKernel
    fun_prop
  have hF_int : Integrable (F t) volume := by
    change Integrable
      (fun y : ℝ => Real.exp (-t) * heatKernel t (x - y) * f (y + c * t)) volume
    have hdata : AEStronglyMeasurable (fun y => f (y + c * t)) volume := by
      exact (hfcont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    have hbound_data : ∀ y, |f (y + c * t)| ≤ M := fun y => hf _
    have hbase :=
      (heatKernel_mul_bounded_integrable ht x hbound_data hdata).const_mul
        (Real.exp (-t))
    exact hbase.congr (Filter.Eventually.of_forall fun y => by ring)
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hhess : Continuous (fun y : ℝ =>
        deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel t z) q) (x - y)) :=
      Chemotaxis.IntervalNeumannFullKernel.continuous_secondDeriv_heatKernel ht |>.comp
        (continuous_const.sub continuous_id)
    have hker : Continuous (fun y : ℝ => heatKernel t (x - y)) := by
      unfold heatKernel
      fun_prop
    have hfshift : Continuous (fun y : ℝ => f (y + c * t)) := by
      exact hfcont.comp (continuous_id.add continuous_const)
    have hfdshift : Continuous (fun y : ℝ => deriv f (y + c * t)) := by
      exact hfdcont.comp (continuous_id.add continuous_const)
    dsimp [F', movingFrameHeatTranslatedIntegrandDeriv]
    exact (continuous_const.mul
      ((hhess.mul hfshift).add
        (hker.mul (continuous_const.mul hfdshift)) |>.sub
        (hker.mul hfshift))).aestronglyMeasurable
  have hC : 0 ≤ C := by
    dsimp [C, Ch, Ck]
    positivity
  have h_bound :
      ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball t (t / 2), ‖F' s y‖ ≤ bound y := by
    filter_upwards with y s hs
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by
      have hlt := (abs_lt.mp hdist).1
      linarith
    have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hhess :=
      Chemotaxis.Paper1.ConvLeibniz.abs_secondDeriv_heatKernel_local_time_le
        ht hs (x - y)
    have hker := abs_heatKernel_local_time_le ht hs (x - y)
    have hcD : |c * deriv f (y + c * s)| ≤ |c| * D := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hfd _) (abs_nonneg c)
    have hinside :
        |deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q) (x - y) *
              f (y + c * s) +
            heatKernel s (x - y) * (c * deriv f (y + c * s)) -
            heatKernel s (x - y) * f (y + c * s)| ≤
          C * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2) := by
      have htri2 := abs_sub
        (heatKernel s (x - y) * (c * deriv f (y + c * s)))
        (heatKernel s (x - y) * f (y + c * s))
      have htri' :
        |deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q) (x - y) *
              f (y + c * s) +
            heatKernel s (x - y) * (c * deriv f (y + c * s)) -
            heatKernel s (x - y) * f (y + c * s)|
            ≤ |deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q)
                  (x - y)| * |f (y + c * s)| +
                (|heatKernel s (x - y)| * |c * deriv f (y + c * s)| +
                  |heatKernel s (x - y)| * |f (y + c * s)|) := by
        calc
          _ = |deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q)
                  (x - y) * f (y + c * s) +
                (heatKernel s (x - y) * (c * deriv f (y + c * s)) -
                  heatKernel s (x - y) * f (y + c * s))| := by ring_nf
          _ ≤ |deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q)
                  (x - y) * f (y + c * s)| +
                |heatKernel s (x - y) * (c * deriv f (y + c * s)) -
                  heatKernel s (x - y) * f (y + c * s)| := abs_add_le _ _
          _ = |deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q)
                  (x - y)| * |f (y + c * s)| +
                |heatKernel s (x - y) * (c * deriv f (y + c * s)) -
                  heatKernel s (x - y) * f (y + c * s)| := by rw [abs_mul]
          _ ≤ _ := by
            exact add_le_add (le_refl _)
              (by simpa [abs_mul] using htri2)
      calc
        _ ≤ _ := htri'
        _ ≤ (Ch * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2)) * M +
              ((Ck * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2)) *
                  (|c| * D) +
                (Ck * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2)) * M) := by
          exact add_le_add
            (mul_le_mul hhess (hf _) (abs_nonneg _) (by positivity))
            (add_le_add
              (mul_le_mul hker hcD (abs_nonneg _) (by positivity))
              (mul_le_mul hker (hf _) (abs_nonneg _) (by positivity)))
        _ = (Ch * M + Ck * (|c| * D + M)) *
              Real.exp (-(1 / (12 * t)) * (x - y) ^ 2) := by ring
        _ = C * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2) := by rfl
    rw [Real.norm_eq_abs]
    dsimp [F', movingFrameHeatTranslatedIntegrandDeriv, bound]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-s) *
          |deriv (fun q : ℝ => deriv (fun z : ℝ => heatKernel s z) q) (x - y) *
                f (y + c * s) +
              heatKernel s (x - y) * (c * deriv f (y + c * s)) -
              heatKernel s (x - y) * f (y + c * s)|
          ≤ Real.exp (-s) *
              (C * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinside (Real.exp_nonneg _)
      _ ≤ 1 * (C * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2)) :=
        mul_le_mul_of_nonneg_right hexp
          (mul_nonneg hC (Real.exp_nonneg _))
      _ = C * Real.exp (-(1 / (12 * t)) * (x - y) ^ 2) := one_mul _
  have hbound_int : Integrable bound volume := by
    have hb : 0 < 1 / (12 * t) := by positivity
    dsimp [bound]
    exact (Chemotaxis.Paper1.ConvLeibniz.integrable_exp_neg_mul_sq_shift hb x).const_mul C
  have h_diff :
      ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball t (t / 2),
        HasDerivAt (fun r : ℝ => F r y) (F' s y) s := by
    filter_upwards with y s hs
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by
      have hlt := (abs_lt.mp hdist).1
      linarith
    exact movingFrameHeatTranslatedIntegrand_hasDerivAt hspos hfderiv
  have hraw :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (bound := bound) (F := F) (F' := F')
      (x₀ := t) (s := Metric.ball t (t / 2))
      hsball hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hpath :
      (fun s : ℝ => wholeLineCauchyMovingHeatOp c s f x) =
        fun s => ∫ y : ℝ, F s y := by
    funext s
    rw [wholeLineCauchyMovingHeatOp_eq_heatOp_translated_input]
    unfold wholeLineCauchyHeatOp modifiedSemigroup heatSemigroup
    change Real.exp (-s) *
        (∫ y : ℝ, heatKernel s (x - y) * f (y + c * s)) =
      ∫ y : ℝ, Real.exp (-s) * heatKernel s (x - y) * f (y + c * s)
    calc
      _ = ∫ y : ℝ, Real.exp (-s) *
          (heatKernel s (x - y) * f (y + c * s)) :=
        (MeasureTheory.integral_const_mul _ _).symm
      _ = _ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        ring
  rw [hpath]
  refine hraw.congr_deriv (Eq.symm ?_)
  let z : ℝ := x + c * t
  let A : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun q : ℝ => deriv (fun w : ℝ => heatKernel t w) q) (z - y) * f y)
  let B : ℝ → ℝ := fun y => Real.exp (-t) *
    (heatKernel t (z - y) * (c * deriv f y))
  let C0 : ℝ → ℝ := fun y => Real.exp (-t) *
    (heatKernel t (z - y) * f y)
  let G : ℝ → ℝ := fun y => A y + B y - C0 y
  have hfmeas : AEStronglyMeasurable f volume := hfcont.aestronglyMeasurable
  have hA : Integrable A volume := by
    have hbase :=
      Chemotaxis.Paper1.ConvLeibniz.secondDeriv_heatKernel_mul_bounded_integrable
        ht z hf hfmeas
    exact (hbase.const_mul (Real.exp (-t))).congr
      (Filter.Eventually.of_forall fun y => by simp [A])
  have hcfdmeas : AEStronglyMeasurable (fun y => c * deriv f y) volume :=
    hfdcont.aestronglyMeasurable.const_mul c
  have hcfd : ∀ y, |c * deriv f y| ≤ |c| * D := by
    intro y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfd y) (abs_nonneg c)
  have hB : Integrable B volume := by
    have hbase := heatKernel_mul_bounded_integrable ht z hcfd hcfdmeas
    exact (hbase.const_mul (Real.exp (-t))).congr
      (Filter.Eventually.of_forall fun y => by simp [B])
  have hC0 : Integrable C0 volume := by
    have hbase := heatKernel_mul_bounded_integrable ht z hf hfmeas
    exact (hbase.const_mul (Real.exp (-t))).congr
      (Filter.Eventually.of_forall fun y => by simp [C0])
  have hG : Integrable G volume := (hA.add hB).sub hC0
  have hsplit : (∫ y : ℝ, G y) =
      (∫ y : ℝ, A y) + (∫ y : ℝ, B y) - (∫ y : ℝ, C0 y) := by
    calc
      (∫ y : ℝ, G y) = ∫ y : ℝ, (A y + B y) - C0 y := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with y
        rfl
      _ = (∫ y : ℝ, A y + B y) - ∫ y : ℝ, C0 y :=
        MeasureTheory.integral_sub (hA.add hB) hC0
      _ = (∫ y : ℝ, A y) + (∫ y : ℝ, B y) - (∫ y : ℝ, C0 y) := by
        rw [MeasureTheory.integral_add hA hB]
  have hAeq : (∫ y : ℝ, A y) = Real.exp (-t) *
      ∫ y : ℝ,
        deriv (fun q : ℝ => deriv (fun w : ℝ => heatKernel t w) q) (z - y) *
          f y := by
    rw [show A = fun y => Real.exp (-t) *
        (deriv (fun q : ℝ => deriv (fun w : ℝ => heatKernel t w) q) (z - y) *
          f y) by rfl,
      MeasureTheory.integral_const_mul]
  have hBeq : (∫ y : ℝ, B y) = Real.exp (-t) *
      ∫ y : ℝ, heatKernel t (z - y) * (c * deriv f y) := by
    rw [show B = fun y => Real.exp (-t) *
        (heatKernel t (z - y) * (c * deriv f y)) by rfl,
      MeasureTheory.integral_const_mul]
  have hCeq : (∫ y : ℝ, C0 y) = Real.exp (-t) *
      ∫ y : ℝ, heatKernel t (z - y) * f y := by
    rw [show C0 = fun y => Real.exp (-t) *
        (heatKernel t (z - y) * f y) by rfl,
      MeasureTheory.integral_const_mul]
  have hBinner :
      (∫ y : ℝ, heatKernel t (z - y) * (c * deriv f y)) =
        c * ∫ y : ℝ, heatKernel t (z - y) * deriv f y := by
    rw [show (fun y => heatKernel t (z - y) * (c * deriv f y)) =
        fun y => c * (heatKernel t (z - y) * deriv f y) by
      funext y; ring,
      MeasureTheory.integral_const_mul]
  have htarget :
      wholeLineCauchyHeatHessOp t f z +
          c * wholeLineCauchyHeatOp t (deriv f) z -
          wholeLineCauchyHeatOp t f z =
        ∫ y : ℝ, G y := by
    unfold wholeLineCauchyHeatHessOp wholeLineCauchyHeatOp modifiedSemigroup
      heatSemigroup
    rw [hsplit, hAeq, hBeq, hCeq, hBinner]
    ring
  have hshift := integral_add_right_eq_self (μ := volume) G (c * t)
  calc
    wholeLineCauchyHeatHessOp t f (x + c * t) +
          c * wholeLineCauchyHeatOp t (deriv f) (x + c * t) -
          wholeLineCauchyHeatOp t f (x + c * t)
        = ∫ y : ℝ, G y := by simpa [z] using htarget
    _ = ∫ y : ℝ, G (y + c * t) := hshift.symm
    _ = ∫ y : ℝ, F' t y := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      simp [G, A, B, C0, F', movingFrameHeatTranslatedIntegrandDeriv, z]
      ring
/-- Physical canonical flux source observed in the frame moving at speed
`c`. -/
def wholeLineCauchyCoMovingFluxSource
    (p : CMParams) (c : ℝ) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (s x : ℝ) : ℝ :=
  (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 (x + c * s)
/-- Physical canonical shifted reaction source in the moving frame. -/
def wholeLineCauchyCoMovingReactionSource
    (p : CMParams) (c : ℝ) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
  (U : WholeLineBUCTrajectory T) (s x : ℝ) : ℝ :=
  (wholeLineCauchyReactionSourceTrajectory p hM hT U s).1 (x + c * s)
/-- The canonical fixed point, totalized outside its construction horizon and
observed in the frame moving at speed `c`.  Only the on-horizon simp theorem
is used in restart identities. -/
def wholeLineCauchyBUCMildFixedPointCoMovingPath
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (c s x : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc (0 : ℝ) T then
    (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall ⟨s, hs⟩).1
      (x + c * s)
  else 0
@[simp] theorem wholeLineCauchyBUCMildFixedPointCoMovingPath_of_mem
    (p : CMParams) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (c s x : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    wholeLineCauchyBUCMildFixedPointCoMovingPath
        p hM hT u₀ hsmall c s x =
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall ⟨s, hs⟩).1
        (x + c * s) := by
  simp [wholeLineCauchyBUCMildFixedPointCoMovingPath, hs]
/-- Physical traveling-wave chemotaxis flux. -/
def wholeLineTravelingWaveFlux
    (p : CMParams) (U V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (U x) ^ p.m * deriv V x
/-- Source paired with the moving modified generator.  The extra `U` in the
shifted reaction exactly compensates the `-I` in the generator. -/
def wholeLineTravelingWaveShiftedSource
    (p : CMParams) (U V : ℝ → ℝ) (x : ℝ) : ℝ :=
  -p.χ * deriv (wholeLineTravelingWaveFlux p U V) x +
    wholeLineCauchyShiftedReaction p U x
/-- Undamped whole-line heat flow in a frame moving at speed `d`. -/
def wholeLineDriftHeatOp
    (d t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp t * wholeLineCauchyMovingHeatOp d t f x
/-- Spatial derivative kernel for the undamped heat flow in a frame moving
at speed `d`. -/
def wholeLineDriftHeatGradOp
    (d t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp t * wholeLineCauchyHeatGradOp t f (x + d * t)
/-- Totalized BUC realization of the undamped drift heat flow. -/
def wholeLineDriftHeatBUCTotalVal
    (d t : ℝ) (f : WholeLineBUC) (x : ℝ) : ℝ :=
  Real.exp t * (wholeLineCauchyHeatBUCTotal t f).1 (x + d * t)
end Chemotaxis.Paper1
end
end


