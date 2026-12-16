-- Prove2me | Definitions.hex_35.hex_38.Def_Chemotaxis_Paper1_WholeLineCauchyStrictPositivity
-- name    : Chemotaxis_Paper1_WholeLineCauchyStrictPositivity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:29:26.796374+00:00
-- url     : https://prove2.me/theorems/3538b702-1702-5d91-a9be-255919877193
-- title:
--   Whole-line comparison estimates for strict positivity
-- statement:
--   The exponentially damped heat evolution of a bounded, measurable, nonnegative datum $u_0$ is strictly positive at every $x\in\mathbb R$ and every $t>0$ if $u_0\ge\delta>0$ on $(-\infty,A]$. An auxiliary maximum principle states that a bounded, sufficiently regular subsolution of $u_t\le u_{xx}+K|u_x|$ on a whole-line time slab never exceeds its initial supremum. There is no zeroth-order term in this comparison. Another auxiliary estimate is $u^a\le M^{a-1}u$ whenever $a\ge1$ and $0\le u\le M$.
--
--   For a bounded uniformly continuous, nonnegative profile differentiable at the point in question, the elliptic relation $v_{xx}=v-u^\gamma$ gives the flux derivative $(u^m v_x)_x=mu^{m-1}u_xv_x+u^m(v-u^\gamma)$. Define the strip coefficients $K_M=|\chi|mM^{m-1}M^\gamma$ and $L_M=2|\chi|M^{m-1}M^\gamma+1+M^\alpha$. If $M\ge0$, $0\le u\le M$, $0\le v\le M^\gamma$, and $|v_x|\le M^\gamma$, the expanded physical equation yields
--
--   $$
--   u_t\ge u_{xx}-K_M|u_x|-L_Mu.
--   $$
--
--   The homogeneous positivity statement and the comparison estimates supply the whole-line ingredients for strict positivity. The strip coefficients quantify the first-order drift and zeroth-order loss in the physical equation.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyStrictPositivity.lean, lines 18-288, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2a.hex_7a.Def_Chemotaxis_Paper1_WholeLineCauchyFluxC1Bootstrap
import Definitions.hex_87.hex_c6.Def_Chemotaxis_Paper1_WholeLineCauchySpaceTimeMaximum
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- **STEP 1 (homogeneous strict positivity).**  The modified heat semigroup of a
nonnegative, bounded, measurable datum that is bounded below by `δ > 0` on a
left half-line `Iic A` is strictly positive everywhere at every positive time.
The strictly-positive heat kernel integrated against a datum that is `≥ δ` on a
set of positive measure is strictly positive; the reaction damping `e^{-t}` only
rescales. Reusable base for the whole-line Cauchy strict-positivity conjunct. -/
theorem wholeLineCauchyHeatOp_pos_of_nonneg_of_pos_atBot
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} {M : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_nonneg : ∀ y, 0 ≤ f y)
    {δ A : ℝ} (hδ : 0 < δ) (hA : ∀ y ≤ A, δ ≤ f y) (x : ℝ) :
    0 < wholeLineCauchyHeatOp t f x := by
  have hg_nonneg : 0 ≤ fun y => heatKernel t (x - y) * f y := by
    intro y; exact mul_nonneg (heatKernel_nonneg ht _) (hf_nonneg y)
  have hg_int : Integrable (fun y => heatKernel t (x - y) * f y) volume :=
    heatKernel_mul_bounded_integrable ht x hf_bd hf_meas
  -- The integrand is strictly positive on `Icc (A-1) A`, a set of measure `1`.
  have hsub : Set.Icc (A - 1) A ⊆ Function.support (fun y => heatKernel t (x - y) * f y) := by
    intro y hy
    have hpos : 0 < heatKernel t (x - y) * f y :=
      mul_pos (heatKernel_pos ht _) (lt_of_lt_of_le hδ (hA y hy.2))
    exact ne_of_gt hpos
  have hmeas_pos : 0 < volume (Function.support (fun y => heatKernel t (x - y) * f y)) := by
    have hIcc : (0 : ENNReal) < volume (Set.Icc (A - 1) A) := by
      rw [Real.volume_Icc]
      simp only [sub_sub_cancel]
      exact ENNReal.ofReal_pos.mpr one_pos
    exact lt_of_lt_of_le hIcc (measure_mono hsub)
  have hint_pos : 0 < ∫ y, heatKernel t (x - y) * f y :=
    (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr hmeas_pos
  -- Unfold `wholeLineCauchyHeatOp = modifiedSemigroup = e^{-t} · heatSemigroup`.
  change 0 < modifiedSemigroup t f x
  rw [modifiedSemigroup, heatSemigroup]
  exact mul_pos (Real.exp_pos _) hint_pos
/-- **Pure-drift weak maximum principle (no zeroth-order term).**  A bounded
space-time-regular trajectory whose PDE is bounded above by `u_xx + K|u_x|`
(a drift subsolution, *no* reaction term) never exceeds its initial ceiling on
the slab.  Proved from the strict-`G` slab driver by the standard `-η t`
perturbation, which supplies the strict negativity the driver needs and is then
removed in the limit `η → 0`.  This is the reusable min/max-side tool the strict
positivity comparison runs on: applying it to `δ - e^{K t} u` turns the linear
drift supersolution into a lower barrier. -/
theorem wholeLineSlabSup_le_of_drift_subsolution
    {T A C K : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hK : 0 ≤ K)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, u t x ≤ A)
    (hinit : ∀ x, u 0 x ≤ C)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => u s x) (deriv (fun s : ℝ => u s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => u t y) (deriv (fun y : ℝ => u t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => u t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => u s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x +
          K * |deriv (fun y : ℝ => u t y) x|) :
    wholeLineSlabSup T u ≤ C := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set η : ℝ := ε / T with hηdef
  have hη : 0 < η := div_pos hε hT
  have hηT : η * T = ε := by rw [hηdef]; field_simp
  set uη : ℝ → ℝ → ℝ := fun t x => u t x - η * t with huηdef
  have hcontη : Continuous (fun q : ℝ × ℝ => uη q.1 q.2) := by
    simp only [huηdef]
    exact hcont.sub ((continuous_const.mul continuous_fst))
  have hupperη : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, uη t x ≤ A := by
    intro t ht x
    have : 0 ≤ η * t := mul_nonneg hη.le ht.1
    simp only [huηdef]
    linarith [hupper t ht x]
  have hinitη : ∀ x, uη 0 x ≤ C := by
    intro x; simp only [huηdef, mul_zero, sub_zero]; exact hinit x
  have hdtη : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => uη s x) (deriv (fun s : ℝ => u s x) t - η) t := by
    intro t x ht
    simp only [huηdef]
    exact (htime ht).sub (((hasDerivAt_id t).const_mul η).congr_deriv (by ring))
  have htimeη : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => uη s x) (deriv (fun s : ℝ => uη s x) t) t := by
    intro t x ht
    exact (hdtη ht).differentiableAt.hasDerivAt
  have hslice : ∀ t : ℝ, (fun y : ℝ => uη t y) = fun y : ℝ => u t y - η * t := by
    intro t; rfl
  have hspace1η : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => uη t y) (deriv (fun y : ℝ => uη t y) x) x := by
    intro t x ht
    have : DifferentiableAt ℝ (fun y : ℝ => uη t y) x := by
      rw [hslice]; exact (hspace1 ht).differentiableAt.sub_const _
    exact this.hasDerivAt
  have hderiv_slice : ∀ t : ℝ,
      (fun y : ℝ => deriv (fun z : ℝ => uη t z) y) =
        fun y : ℝ => deriv (fun z : ℝ => u t z) y := by
    intro t; funext y
    simp only [huηdef]
    exact deriv_sub_const _
  have hspace2η : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => uη t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => uη t z) y) x) x := by
    intro t x ht
    have : DifferentiableAt ℝ (fun y : ℝ => deriv (fun z : ℝ => uη t z) y) x := by
      rw [hderiv_slice]; exact (hspace2 ht).differentiableAt
    exact this.hasDerivAt
  have hpdeη : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => uη s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => uη t z) y) x +
          K * |deriv (fun y : ℝ => uη t y) x| + (fun _ : ℝ => -η) (uη t x) := by
    intro t x ht
    have hdt : deriv (fun s : ℝ => uη s x) t = deriv (fun s : ℝ => u s x) t - η :=
      (hdtη ht).deriv
    have hd2 : deriv (fun y : ℝ => deriv (fun z : ℝ => uη t z) y) x =
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x := by
      rw [hderiv_slice]
    have hd1 : deriv (fun y : ℝ => uη t y) x = deriv (fun y : ℝ => u t y) x := by
      rw [hslice]; exact deriv_sub_const _
    simp only [hdt, hd2, hd1]
    have := hpde (x := x) ht
    linarith
  have hdriver : wholeLineSlabSup T uη ≤ C :=
    wholeLineSlabSup_le_of_scalar_pde hT hK hcontη hupperη hinitη
      continuous_const (fun _ => by simpa using neg_neg_iff_pos.mpr hη)
      htimeη hspace1η hspace2η hpdeη
  have hkey : ∀ a ∈ wholeLineSlabValues T u, a ≤ C + ε := by
    rintro a ⟨t, ht, x, rfl⟩
    have hle : uη t x ≤ wholeLineSlabSup T uη :=
      le_wholeLineSlabSup hT.le hupperη ht x
    have hηt : η * t ≤ η * T := mul_le_mul_of_nonneg_left ht.2 hη.le
    have hueq : u t x = uη t x + η * t := by simp only [huηdef]; ring
    calc u t x = uη t x + η * t := hueq
      _ ≤ wholeLineSlabSup T uη + η * T := add_le_add hle hηt
      _ ≤ C + η * T := by linarith
      _ = C + ε := by rw [hηT]
  exact csSup_le (wholeLineSlabValues_nonempty hT.le u) hkey
/-- On a nonnegative interval, a power with exponent at least one is bounded
by its endpoint slope times the base.  This is the factorization used to turn
the zeroth-order chemotaxis term into a linear-in-`u` bound. -/
theorem rpow_le_endpoint_rpow_sub_one_mul
    {u M a : ℝ} (ha : 1 ≤ a) (hu0 : 0 ≤ u) (huM : u ≤ M) :
    u ^ a ≤ M ^ (a - 1) * u := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  by_cases hu : u = 0
  · subst u
    have hane : a ≠ 0 := ne_of_gt ha0
    simp [Real.zero_rpow hane]
  · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have hpow : u ^ a = u ^ (a - 1) * u := by
      calc
        u ^ a = u ^ ((a - 1) + 1) := by ring_nf
        _ = u ^ (a - 1) * u ^ (1 : ℝ) := by
          rw [Real.rpow_add hupos]
        _ = u ^ (a - 1) * u := by rw [Real.rpow_one]
    have hm1 : 0 ≤ a - 1 := sub_nonneg.mpr ha
    have hle : u ^ (a - 1) ≤ M ^ (a - 1) :=
      Real.rpow_le_rpow hupos.le huM hm1
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hle hupos.le
/-- Product/elliptic expansion of the physical chemotaxis flux at a
nonnegative differentiable profile. -/
theorem wholeLineChemotaxisFlux_deriv_eq_of_nonneg
    (p : CMParams) {u : ℝ → ℝ} {x : ℝ}
    (hu : IsCUnifBdd u) (hu0 : ∀ y, 0 ≤ u y)
    (hux : HasDerivAt u (deriv u x) x) :
    deriv (wholeLineChemotaxisFlux p u) x =
      p.m * (u x) ^ (p.m - 1) * deriv u x *
          deriv (frozenElliptic p u) x +
        (u x) ^ p.m * (frozenElliptic p u x - (u x) ^ p.γ) := by
  exact (wholeLineChemotaxisFlux_hasDerivAt p hu hu0 hux).deriv
/-- Uniform coefficient of the first-order drift on the strip `[0,M]`. -/
def wholeLineCauchyStrictPositivityDriftRate (p : CMParams) (M : ℝ) : ℝ :=
  |p.χ| * p.m * M ^ (p.m - 1) * M ^ p.γ
/-- Uniform zeroth-order loss rate on the strip `[0,M]`. -/
def wholeLineCauchyStrictPositivityZeroRate (p : CMParams) (M : ℝ) : ℝ :=
  |p.χ| * M ^ (p.m - 1) * (2 * M ^ p.γ) + (1 + M ^ p.α)
/-- The expanded physical equation has a linear drift/zeroth-order lower
bound on every nonnegative bounded strip. -/
theorem wholeLineCauchy_physical_pde_drift_lower_bound
    (p : CMParams) {M u ux vx v ut uxx : ℝ}
    (hM : 0 ≤ M) (hu0 : 0 ≤ u) (huM : u ≤ M)
    (hv0 : 0 ≤ v) (hvM : v ≤ M ^ p.γ)
    (hvx : |vx| ≤ M ^ p.γ)
    (hpde : ut = uxx - p.χ *
        (p.m * u ^ (p.m - 1) * ux * vx +
          u ^ p.m * (v - u ^ p.γ)) + u * (1 - u ^ p.α)) :
    uxx - wholeLineCauchyStrictPositivityZeroRate p M * u -
          wholeLineCauchyStrictPositivityDriftRate p M * |ux| ≤ ut := by
  have hMpow_m1 : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM _
  have hMpow_g : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM _
  have hMpow_a : 0 ≤ M ^ p.α := Real.rpow_nonneg hM _
  have hum1 : u ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
    Real.rpow_le_rpow hu0 huM (sub_nonneg.mpr p.hm)
  have hum : u ^ p.m ≤ M ^ (p.m - 1) * u :=
    rpow_le_endpoint_rpow_sub_one_mul p.hm hu0 huM
  have hug : u ^ p.γ ≤ M ^ p.γ :=
    Real.rpow_le_rpow hu0 huM (zero_le_one.trans p.hγ)
  have hua : u ^ p.α ≤ M ^ p.α :=
    Real.rpow_le_rpow hu0 huM (zero_le_one.trans p.hα)
  have hvabs : |v| ≤ M ^ p.γ := by
    rw [abs_of_nonneg hv0]
    exact hvM
  have hugabs : |u ^ p.γ| ≤ M ^ p.γ := by
    rw [abs_of_nonneg (Real.rpow_nonneg hu0 _)]
    exact hug
  have hvsub : |v - u ^ p.γ| ≤ 2 * M ^ p.γ := by
    calc
      |v - u ^ p.γ| ≤ |v| + |u ^ p.γ| := abs_sub _ _
      _ ≤ M ^ p.γ + M ^ p.γ := add_le_add hvabs hugabs
      _ = 2 * M ^ p.γ := by ring
  have hdrift_abs :
      |-p.χ * (p.m * u ^ (p.m - 1) * ux * vx)| ≤
        wholeLineCauchyStrictPositivityDriftRate p M * |ux| := by
    calc
      |-p.χ * (p.m * u ^ (p.m - 1) * ux * vx)| =
          |p.χ| * p.m * u ^ (p.m - 1) * |ux| * |vx| := by
            rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (zero_le_one.trans p.hm),
              abs_of_nonneg (Real.rpow_nonneg hu0 _)]
            ring
      _ ≤ wholeLineCauchyStrictPositivityDriftRate p M * |ux| := by
        have hcoef0 : 0 ≤ |p.χ| * p.m :=
          mul_nonneg (abs_nonneg _) (zero_le_one.trans p.hm)
        have hux0 : 0 ≤ |ux| := abs_nonneg _
        have huv : u ^ (p.m - 1) * |vx| ≤
            M ^ (p.m - 1) * M ^ p.γ :=
          mul_le_mul hum1 hvx (abs_nonneg _) hMpow_m1
        dsimp [wholeLineCauchyStrictPositivityDriftRate]
        calc
          |p.χ| * p.m * u ^ (p.m - 1) * |ux| * |vx| =
              (|p.χ| * p.m) * |ux| * (u ^ (p.m - 1) * |vx|) := by ring
          _ ≤ (|p.χ| * p.m) * |ux| *
                (M ^ (p.m - 1) * M ^ p.γ) :=
            mul_le_mul_of_nonneg_left huv (mul_nonneg hcoef0 hux0)
          _ = |p.χ| * p.m * M ^ (p.m - 1) * M ^ p.γ * |ux| := by ring
  have hdrift :
      -(wholeLineCauchyStrictPositivityDriftRate p M * |ux|) ≤
        -p.χ * (p.m * u ^ (p.m - 1) * ux * vx) :=
    neg_le_of_abs_le hdrift_abs
  have hchem_abs :
      |-p.χ * (u ^ p.m * (v - u ^ p.γ))| ≤
        (|p.χ| * M ^ (p.m - 1) * (2 * M ^ p.γ)) * u := by
    calc
      |-p.χ * (u ^ p.m * (v - u ^ p.γ))| =
          |p.χ| * u ^ p.m * |v - u ^ p.γ| := by
            rw [abs_mul, abs_neg, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg hu0 _)]
            ring
      _ ≤ |p.χ| * (M ^ (p.m - 1) * u) * (2 * M ^ p.γ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hum (abs_nonneg _)) hvsub
          (abs_nonneg _) (mul_nonneg (abs_nonneg _)
            (mul_nonneg hMpow_m1 hu0))
      _ = (|p.χ| * M ^ (p.m - 1) * (2 * M ^ p.γ)) * u := by ring
  have hchem :
      -((|p.χ| * M ^ (p.m - 1) * (2 * M ^ p.γ)) * u) ≤
        -p.χ * (u ^ p.m * (v - u ^ p.γ)) :=
    neg_le_of_abs_le hchem_abs
  have hreaction_inner : -(1 + M ^ p.α) ≤ 1 - u ^ p.α := by
    linarith
  have hreaction : -(1 + M ^ p.α) * u ≤ u * (1 - u ^ p.α) := by
    have := mul_le_mul_of_nonneg_right hreaction_inner hu0
    nlinarith
  rw [hpde]
  dsimp [wholeLineCauchyStrictPositivityZeroRate]
  linarith
end Chemotaxis.Paper1
end
end


