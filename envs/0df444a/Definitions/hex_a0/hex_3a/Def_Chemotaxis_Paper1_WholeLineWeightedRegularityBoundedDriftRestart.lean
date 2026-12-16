-- Prove2me | Definitions.hex_a0.hex_3a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBoundedDriftRestart
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityBoundedDriftRestart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:17:10.287963+00:00
-- url     : https://prove2.me/theorems/a03acb83-da1b-547a-bf7a-7d606b9a8825
-- title:
--   Positive-time spatial derivative continuity and joint differentiability
-- statement:
--   An auxiliary differentiability criterion gives the full derivative of a real-valued function of $(t,x)$ at a point where it has a time derivative along the fixed spatial slice and a spatial partial derivative that is jointly continuous at the point. For the canonical whole-line mild fixed point with $M,T\ge0$, initial data in $BUC(\mathbb R)$, and mild-map contraction rate strictly below $1$, the spatial derivative is continuous in time uniformly in space at the positive slices covered by the compact-window spatial Hölder bounds. At strictly interior times $0<t<T$, the spatial derivative is jointly continuous in space and time under the positive-window regularity hypotheses, and the population has the full derivative with physical PDE time component
--   $$
--   Du(t,x)[h,k]=h\,\partial_tu(t,x)+k\,\partial_xu(t,x).
--   $$
--
--   These facts give the two-variable derivative of the mild fixed point at positive interior points, with the time component supplied by the physical equation and the space component by the continuous spatial derivative.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityBoundedDriftRestart.lean, lines 23-407, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e9.hex_59.Def_Chemotaxis_Paper1_WholeLineCauchyTimeRegularity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Interval Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Separate time differentiability and a jointly continuous spatial
derivative give the full derivative on a product.  Only the spatial partial
has to be continuous: the proof splits an increment first in space at the new
time and then in time at the fixed base point. -/
theorem hasFDerivAt_prod_of_time_slice_of_spatial_continuousAt
    {f ft fx : ℝ → ℝ → ℝ} {t x : ℝ}
    (htime : HasDerivAt (fun r => f r x) (ft t x) t)
    (hspace : ∀ᶠ r in 𝓝 t, ∀ y, HasDerivAt (f r) (fx r y) y)
    (hfx : ContinuousAt (fun q : ℝ × ℝ => fx q.1 q.2) (t, x)) :
    HasFDerivAt
      (fun q : ℝ × ℝ => f q.1 q.2)
      (ft t x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fx t x • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, x) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro eps heps
  have htimeO := htime.hasFDerivAt.isLittleO
  have htimeBound := htimeO.bound (half_pos heps)
  have htimeProd : ∀ᶠ q in 𝓝 (t, x),
      ‖f q.1 x - f t x - (ft t x) * (q.1 - t)‖ ≤
        (eps / 2) * ‖q.1 - t‖ := by
    have hfst : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 (t, x)) (𝓝 t) :=
      continuousAt_fst
    filter_upwards [hfst.eventually htimeBound] with q hq
    simpa [mul_comm] using hq
  have hspaceProd : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, x),
      ∀ y, HasDerivAt (f q.1) (fx q.1 y) y :=
    (show Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 (t, x)) (𝓝 t) from
      continuousAt_fst).eventually hspace
  rw [Metric.continuousAt_iff] at hfx
  obtain ⟨delta, hdelta, hfxClose⟩ := hfx (eps / 2) (half_pos heps)
  filter_upwards [htimeProd, hspaceProd,
    Metric.ball_mem_nhds (t, x) hdelta] with q htimeQ hspaceQ hq
  have hqdist : dist q (t, x) < delta := Metric.mem_ball.mp hq
  have hqt : dist q.1 t < delta := by
    exact (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hqdist)
  have hqx : dist q.2 x < delta := by
    exact (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hqdist)
  let g : ℝ → ℝ := fun z => f q.1 z - fx t x * z
  have hg : ∀ z, HasDerivAt g (fx q.1 z - fx t x) z := by
    intro z
    have hlin : HasDerivAt (fun w : ℝ => fx t x * w) (fx t x) z := by
      simpa using (hasDerivAt_id z).const_mul (fx t x)
    exact (hspaceQ z).sub hlin
  have hspatial : ‖g q.2 - g x‖ ≤ (eps / 2) * ‖q.2 - x‖ := by
    apply (convex_uIcc x q.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun z => fx q.1 z - fx t x)
      (fun z _ => (hg z).hasDerivWithinAt) _ left_mem_uIcc right_mem_uIcc
    intro z hz
    have hzx : dist z x ≤ dist q.2 x := by
      simpa [dist_comm] using Real.dist_left_le_of_mem_uIcc hz
    have hpair : dist (q.1, z) (t, x) < delta := by
      simp only [Prod.dist_eq]
      exact max_lt hqt (hzx.trans_lt hqx)
    have hclose := hfxClose hpair
    simpa [Real.dist_eq, Real.norm_eq_abs] using hclose.le
  have hcoordT : ‖q.1 - t‖ ≤ ‖q - (t, x)‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hcoordX : ‖q.2 - x‖ ≤ ‖q - (t, x)‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  change
    ‖f q.1 q.2 - f t x -
        (ft t x • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fx t x • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - (t, x))‖ ≤
      eps * ‖q - (t, x)‖
  calc
    _ = ‖(g q.2 - g x) +
          (f q.1 x - f t x - ft t x * (q.1 - t))‖ := by
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      dsimp [g]
      congr 1
      ring
    _ ≤ ‖g q.2 - g x‖ +
          ‖f q.1 x - f t x - ft t x * (q.1 - t)‖ := norm_add_le _ _
    _ ≤ (eps / 2) * ‖q.2 - x‖ +
          (eps / 2) * ‖q.1 - t‖ := add_le_add hspatial htimeQ
    _ ≤ (eps / 2) * ‖q - (t, x)‖ +
          (eps / 2) * ‖q - (t, x)‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hcoordX (half_pos heps).le)
        (mul_le_mul_of_nonneg_left hcoordT (half_pos heps).le)
    _ = eps * ‖q - (t, x)‖ := by ring
/-- On every strictly positive canonical slice, BUC continuity together with
the compact-window Holder bound on `u_x` upgrades to uniform-in-space time
continuity of `u_x`. -/
theorem wholeLineCauchyBUCMildFixedPoint_spatial_deriv_uniformContinuousAt_positive
    (p : CMParams) {M T theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (z : Set.Icc (0 : ℝ) T) (hz : 0 < z.1) (hzT : z.1 < T)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta) :
    ∀ eps > 0, ∃ delta > 0, ∀ s,
      |s - z.1| < delta → ∀ x,
      |deriv
          (fun y : ℝ =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1 y) x -
        deriv
          (fun y : ℝ =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) z.1).1 y) x| < eps := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let E : ℝ → WholeLineBUC := wholeLineBUCTrajectoryExtend hT U
  let a : ℝ := z.1 / 2
  let b : ℝ := (z.1 + T) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith [z.2.2]
  have hbT : b ≤ T := by dsimp [b]; linarith
  have hztWindow : z.1 ∈ Set.Icc a b := by
    dsimp [a, b]
    constructor <;> linarith
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_deriv_Ceta_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        heta0 heta1 hrel with
    ⟨H, hH, hholder⟩
  have hEcont : Continuous E := by
    simpa [E] using wholeLineBUCTrajectoryExtend_continuous hT U
  intro eps heps
  let r : ℝ := (eps / (8 * (H + 1))) ^ (1 / eta)
  have hden : 0 < 8 * (H + 1) := by positivity
  have hr : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos (div_pos heps hden) _
  have hrpow : r ^ eta = eps / (8 * (H + 1)) := by
    dsimp [r]
    rw [← Real.rpow_mul (div_pos heps hden).le, one_div,
      inv_mul_cancel₀ (ne_of_gt heta0), Real.rpow_one]
  let d : ℝ := eps * r / 8
  have hd : 0 < d := by dsimp [d]; positivity
  have hEAt : ContinuousAt E z.1 := hEcont.continuousAt
  rw [Metric.continuousAt_iff] at hEAt
  obtain ⟨deltaE, hdeltaE, hclose⟩ := hEAt d hd
  let delta : ℝ := min deltaE (min (z.1 - a) (b - z.1))
  have hza : 0 < z.1 - a := by dsimp [a]; linarith
  have hbz : 0 < b - z.1 := by dsimp [b]; linarith
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min hdeltaE (lt_min hza hbz)
  refine ⟨delta, hdelta, ?_⟩
  intro s hs x
  have hsE : dist s z.1 < deltaE := by
    rw [Real.dist_eq]
    exact hs.trans_le (min_le_left _ _)
  have hsWindow : s ∈ Set.Icc a b := by
    have hsInner : |s - z.1| < min (z.1 - a) (b - z.1) :=
      hs.trans_le (min_le_right deltaE _)
    have hsa : |s - z.1| < z.1 - a :=
      hsInner.trans_le (min_le_left _ _)
    have hsb : |s - z.1| < b - z.1 :=
      hsInner.trans_le (min_le_right _ _)
    constructor
    · have := neg_abs_le (s - z.1)
      linarith
    · have := le_abs_self (s - z.1)
      linarith
  have hspos : 0 < s := ha.trans_le hsWindow.1
  have hsT : s ≤ T := hsWindow.2.trans hbT
  let zs : Set.Icc (0 : ℝ) T := ⟨s, hspos.le, hsT⟩
  have hexts : E s = U zs := by
    exact wholeLineBUCTrajectoryExtend_eq hT U zs.2
  have hextz : E z.1 = U z := by
    exact wholeLineBUCTrajectoryExtend_eq hT U z.2
  have hEs : ∀ y, HasDerivAt (E s).1 (deriv (E s).1 y) y := by
    intro y
    have h := wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
      p hM hT u₀ hsmall zs hspos y
    rw [hexts]
    exact h.differentiableAt.hasDerivAt
  have hEz : ∀ y, HasDerivAt (E z.1).1 (deriv (E z.1).1 y) y := by
    intro y
    have h := wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
      p hM hT u₀ hsmall z hz y
    rw [hextz]
    exact h.differentiableAt.hasDerivAt
  have hdist : dist (E s) (E z.1) < d := hclose hsE
  have hval : ∀ y, |(E s).1 y - (E z.1).1 y| ≤ dist (E s) (E z.1) := by
    intro y
    calc
      |(E s).1 y - (E z.1).1 y| = |(E s - E z.1).1 y| := rfl
      _ ≤ ‖E s - E z.1‖ := WholeLineBUC.abs_apply_le_norm (E s - E z.1) y
      _ = dist (E s) (E z.1) :=
        (WholeLineBUC.dist_eq_norm_sub (E s) (E z.1)).symm
  have hinterp := deriv_sub_abs_le_of_common_holder
    hH heta0 hr hEs hEz (hholder s hsWindow) (hholder z.1 hztWindow)
      hval x
  have hfirst : 2 * H * r ^ eta < eps / 2 := by
    rw [hrpow]
    have hfrac : H / (H + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc
      2 * H * (eps / (8 * (H + 1))) =
          eps / 4 * (H / (H + 1)) := by field_simp; ring
      _ < eps / 4 * 1 :=
        mul_lt_mul_of_pos_left hfrac (by positivity)
      _ < eps / 2 := by linarith
  have hsecond : 2 * dist (E s) (E z.1) / r < eps / 2 := by
    have hnum : 2 * dist (E s) (E z.1) < eps * r / 4 := by
      dsimp [d] at hdist
      linarith
    rw [div_lt_iff₀ hr]
    nlinarith
  simpa [E, U] using hinterp.trans_lt (by linarith)
/-- The spatial derivative of the canonical population is jointly continuous
at every positive interior space-time point. -/
theorem wholeLineCauchyBUCMildFixedPoint_spatial_deriv_jointContinuousAt_positive
    (p : CMParams) {M T theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (z : Set.Icc (0 : ℝ) T) (hz : 0 < z.1) (hzT : z.1 < T)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta) (x : ℝ) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    ContinuousAt
      (fun q : ℝ × ℝ => deriv
        (fun y : ℝ => (wholeLineBUCTrajectoryExtend hT U q.1).1 y) q.2)
      (z.1, x) := by
  dsimp only
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let a : ℝ := z.1 / 2
  let b : ℝ := (z.1 + T) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith [z.2.2]
  have hbT : b ≤ T := by dsimp [b]; linarith
  have hzWindow : z.1 ∈ Set.Icc a b := by
    dsimp [a, b]
    constructor <;> linarith
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_deriv_Ceta_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        heta0 heta1 hrel with
    ⟨H, hH, hholder⟩
  rw [Metric.continuousAt_iff]
  intro eps heps
  obtain ⟨deltaT, hdeltaT, htime⟩ :=
    wholeLineCauchyBUCMildFixedPoint_spatial_deriv_uniformContinuousAt_positive
      p hM hT u₀ hsmall z hz hzT htheta0 htheta1
        heta0 heta1 hrel (eps / 2) (half_pos heps)
  let deltaX : ℝ := (eps / (2 * (H + 1))) ^ (1 / eta)
  have hden : 0 < 2 * (H + 1) := by positivity
  have hdeltaX : 0 < deltaX := by
    dsimp [deltaX]
    exact Real.rpow_pos_of_pos (div_pos heps hden) _
  have hdeltaXpow : deltaX ^ eta = eps / (2 * (H + 1)) := by
    dsimp [deltaX]
    rw [← Real.rpow_mul (div_pos heps hden).le, one_div,
      inv_mul_cancel₀ (ne_of_gt heta0), Real.rpow_one]
  let delta : ℝ := min deltaT
    (min deltaX (min (z.1 - a) (b - z.1)))
  have hza : 0 < z.1 - a := by dsimp [a]; linarith
  have hbz : 0 < b - z.1 := by dsimp [b]; linarith
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min hdeltaT
      (lt_min hdeltaX (lt_min hza hbz))
  refine ⟨delta, hdelta, ?_⟩
  intro q hq
  have hqmax : max (dist q.1 z.1) (dist q.2 x) < delta := by
    simpa [Prod.dist_eq] using hq
  have hqtDelta : dist q.1 z.1 < delta :=
    (le_max_left _ _).trans_lt hqmax
  have hqxDelta : dist q.2 x < delta :=
    (le_max_right _ _).trans_lt hqmax
  have hqt : |q.1 - z.1| < deltaT := by
    rw [← Real.dist_eq]
    exact hqtDelta.trans_le (min_le_left _ _)
  have hqx : |q.2 - x| < deltaX := by
    rw [← Real.dist_eq]
    exact hqxDelta.trans_le
      ((min_le_right deltaT _).trans (min_le_left _ _))
  have hqWindow : q.1 ∈ Set.Icc a b := by
    have hinner : dist q.1 z.1 < min (z.1 - a) (b - z.1) :=
      hqtDelta.trans_le
        ((min_le_right deltaT _).trans (min_le_right deltaX _))
    rw [Real.dist_eq] at hinner
    have hleft : |q.1 - z.1| < z.1 - a :=
      hinner.trans_le (min_le_left _ _)
    have hright : |q.1 - z.1| < b - z.1 :=
      hinner.trans_le (min_le_right _ _)
    constructor
    · have := neg_abs_le (q.1 - z.1)
      linarith
    · have := le_abs_self (q.1 - z.1)
      linarith
  have htimeAt := htime q.1 hqt x
  have hspace :
      |deriv
          (fun y : ℝ =>
            (wholeLineBUCTrajectoryExtend hT U q.1).1 y) q.2 -
        deriv
          (fun y : ℝ =>
            (wholeLineBUCTrajectoryExtend hT U q.1).1 y) x| ≤ eps / 2 := by
    have hpow : |q.2 - x| ^ eta < deltaX ^ eta :=
      Real.rpow_lt_rpow (abs_nonneg _) hqx heta0
    have hraw := hholder q.1 hqWindow q.2 x
    calc
      _ ≤ H * |q.2 - x| ^ eta := hraw
      _ ≤ H * deltaX ^ eta :=
        mul_le_mul_of_nonneg_left hpow.le hH
      _ = eps / 2 * (H / (H + 1)) := by
        rw [hdeltaXpow]
        field_simp
      _ ≤ eps / 2 := by
        have hfrac : H / (H + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        simpa using mul_le_mul_of_nonneg_left hfrac (half_pos heps).le
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt (by
    simpa [U] using add_lt_add_of_le_of_lt hspace htimeAt)
/-- Full space-time derivative of the canonical population at a positive
interior point.  The time component is the already proved physical PDE
derivative; the product differentiability is supplied by joint continuity of
the spatial derivative, not by differentiating the nonlinear flux. -/
theorem wholeLineCauchyBUCMildFixedPoint_joint_hasFDerivAt_positive
    (p : CMParams) {M T theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (z : Set.Icc (0 : ℝ) T) (hz : 0 < z.1) (hzT : z.1 < T)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ w : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall w).1 y ∈
        Set.Icc (0 : ℝ) M)
    (x : ℝ) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    HasFDerivAt
      (fun q : ℝ × ℝ =>
        (wholeLineBUCTrajectoryExtend hT U q.1).1 q.2)
      (deriv (fun r : ℝ =>
          (wholeLineBUCTrajectoryExtend hT U r).1 x) z.1 •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y : ℝ =>
          (wholeLineBUCTrajectoryExtend hT U z.1).1 y) x •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (z.1, x) := by
  dsimp only
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let f : ℝ → ℝ → ℝ := fun r y =>
    (wholeLineBUCTrajectoryExtend hT U r).1 y
  let ft : ℝ → ℝ → ℝ := fun r y => deriv (fun q => f q y) r
  let fx : ℝ → ℝ → ℝ := fun r y => deriv (f r) y
  have htimeRaw :=
    wholeLineCauchyBUCMildFixedPoint_time_hasDerivAt_positive
      p hM hT u₀ hsmall hz hzT htheta0 htheta1
        heta0 heta1 hrel hstrip x
  have htime : HasDerivAt (fun r => f r x) (ft z.1 x) z.1 := by
    simpa [f, ft, U] using htimeRaw.differentiableAt.hasDerivAt
  have hspace : ∀ᶠ r in 𝓝 z.1, ∀ y,
      HasDerivAt (f r) (fx r y) y := by
    filter_upwards [Ioo_mem_nhds hz hzT] with r hr
    intro y
    let zr : Set.Icc (0 : ℝ) T := ⟨r, hr.1.le, hr.2.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT U r = U zr :=
      wholeLineBUCTrajectoryExtend_eq hT U zr.2
    have hs := wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
      p hM hT u₀ hsmall zr hr.1 y
    simpa [f, fx, hext] using hs.differentiableAt.hasDerivAt
  have hfx : ContinuousAt (fun q : ℝ × ℝ => fx q.1 q.2) (z.1, x) := by
    simpa [fx, f, U] using
      wholeLineCauchyBUCMildFixedPoint_spatial_deriv_jointContinuousAt_positive
        p hM hT u₀ hsmall z hz hzT htheta0 htheta1
          heta0 heta1 hrel x
  simpa [f, ft, fx, U] using
    hasFDerivAt_prod_of_time_slice_of_spatial_continuousAt
      htime hspace hfx
end Chemotaxis.Paper1
end
end


