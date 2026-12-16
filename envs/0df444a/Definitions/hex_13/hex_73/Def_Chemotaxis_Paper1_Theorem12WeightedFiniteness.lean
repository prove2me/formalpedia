-- Prove2me | Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_Theorem12WeightedFiniteness
-- name    : Chemotaxis_Paper1_Theorem12WeightedFiniteness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:08.251421+00:00
-- url     : https://prove2.me/theorems/13732619-2655-5ee2-9c93-9777badf3905
-- title:
--   Exponentially conjugated heat operators on the real line
-- statement:
--   For a jointly measurable nonnegative kernel $K$ on $\mathbb R^2$, assume that each row is integrable with mass one and that each column is integrable with mass one. The auxiliary contraction statement applies to every measurable real-valued $q$ with integrable square, without requiring $q\ge0$. It gives integrability of $(Kq)^2$ and $\int_{\mathbb R}(Kq)^2\le\int_{\mathbb R}q^2$, where $Kq(x)=\int_{\mathbb R}K(x,y)q(y)\,dy$.
--
--   For the heat kernel $G_t$, the conjugation factor, translated kernel, and moving heat operator are defined by
--   $$
--   g(t)=e^{(\eta^2-c\eta)t},\qquad H_t(x,y)=G_t\bigl(x+(c-2\eta)t-y\bigr),\qquad T_tq(x)=g(t)\int_{\mathbb R}H_t(x,y)q(y)\,dy.
--   $$
--   The kernel is jointly measurable for all real $\eta,c,t$. For $t>0$ it is nonnegative and every row and column is integrable with mass one. For $t>0$ and measurable $q$ with integrable square, $(T_tq)^2$ is integrable and $\|T_tq\|_{L^2(\mathbb R)}\le g(t)\|q\|_{L^2(\mathbb R)}$. The differentiated operator replaces $G_t$ by $G_t'$ at the same shifted argument, while a separate kernel is defined by $\sqrt{\pi t}\,|G_t'|$ at that argument. The weighted reaction difference is $e^{\eta x}(F_\alpha(u_2(x))-F_\alpha(u_1(x)))$, where $F_\alpha$ is the reaction function.
--
--   The mass conditions yield a whole-line estimate for signed perturbations, with the scalar conjugation factor accounting for the moving heat operator's norm bound. The gradient operator and reaction difference specify the corresponding terms in the weighted evolution.
-- source:
--   Chemotaxis/Paper1/Theorem12WeightedFiniteness.lean, lines 22-338, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2c.hex_1d.Def_Chemotaxis_PDE_HeatSemigroup
import Definitions.hex_e3.hex_4e.Def_Chemotaxis_Paper1_Lemma53Full
import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem markovKernel_signed_l2_contraction
    (K : ℝ → ℝ → ℝ) (q : ℝ → ℝ)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    (hrow_int : ∀ x, Integrable (K x))
    (hrow_mass : ∀ x, ∫ y : ℝ, K x y = 1)
    (hcol_int : ∀ y, Integrable (fun x => K x y))
    (hcol_mass : ∀ y, ∫ x : ℝ, K x y = 1)
    (hq_meas : Measurable q)
    (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun x => (∫ y : ℝ, K x y * q y) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, K x y * q y) ^ 2) ≤
        ∫ y : ℝ, q y ^ 2 := by
  let T : ℝ → ℝ := fun x => ∫ y : ℝ, K x y * |q y|
  let R : ℝ → ℝ := fun x => ∫ y : ℝ, K x y * q y
  have hT := markovKernel_l2_contraction K q hK_meas hK_nn
    hrow_int hrow_mass hcol_int hcol_mass hq_meas hq_sq
  have hR_strong : StronglyMeasurable R := by
    apply StronglyMeasurable.integral_prod_right
    exact (hK_meas.mul (hq_meas.comp measurable_snd)).stronglyMeasurable
  have hpoint : ∀ x, R x ^ 2 ≤ T x ^ 2 := by
    intro x
    have habs : |R x| ≤ T x := by
      dsimp only [R, T]
      calc
        |∫ y : ℝ, K x y * q y| ≤
            ∫ y : ℝ, ‖K x y * q y‖ := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun y => K x y * q y))
        _ = ∫ y : ℝ, K x y * |q y| := by
          apply integral_congr_ae
          filter_upwards with y
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn x y)]
    have hT0 : 0 ≤ T x := by
      dsimp only [T]
      exact integral_nonneg fun y => mul_nonneg (hK_nn x y) (abs_nonneg _)
    have hsquare := (sq_le_sq₀ (abs_nonneg (R x)) hT0).2 habs
    simpa [sq_abs] using hsquare
  have hR_int : Integrable (fun x => R x ^ 2) := by
    refine Integrable.mono' hT.1 (hR_strong.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨by simpa [R] using hR_int, ?_⟩
  calc
    (∫ x : ℝ, (∫ y : ℝ, K x y * q y) ^ 2) =
        ∫ x : ℝ, R x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ, T x ^ 2 := integral_mono hR_int hT.1 hpoint
    _ ≤ ∫ y : ℝ, q y ^ 2 := hT.2
/-- Growth factor of the heat flow after the exponential conjugation and
translation to the frame moving at speed `c`. -/
def weightedMovingHeatGrowth (eta c t : ℝ) : ℝ :=
  Real.exp ((eta ^ 2 - c * eta) * t)
/-- The translated Gaussian Markov kernel left after exponential
conjugation. -/
def weightedMovingHeatMarkovKernel
    (eta c t x y : ℝ) : ℝ :=
  heatKernel t (x + (c - 2 * eta) * t - y)
/-- The conjugated heat semigroup `M_eta S_c(t) M_eta⁻¹`. -/
def weightedMovingHeatEta
    (eta c t : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
    ∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y * q y
theorem weightedMovingHeatMarkovKernel_measurable
    (eta c t : ℝ) :
    Measurable
      (Function.uncurry (weightedMovingHeatMarkovKernel eta c t)) := by
  unfold weightedMovingHeatMarkovKernel Function.uncurry heatKernel
  fun_prop
theorem weightedMovingHeatMarkovKernel_nonneg
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    0 ≤ weightedMovingHeatMarkovKernel eta c t x y := by
  exact heatKernel_nonneg ht _
theorem weightedMovingHeatMarkovKernel_row_integrable
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    Integrable (weightedMovingHeatMarkovKernel eta c t x) := by
  exact heatKernel_translated_integrable ht (x + (c - 2 * eta) * t)
theorem weightedMovingHeatMarkovKernel_row_mass
    {t : ℝ} (ht : 0 < t) (eta c x : ℝ) :
    ∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y = 1 := by
  simpa [weightedMovingHeatMarkovKernel] using
    heatKernel_integral_translated ht (x + (c - 2 * eta) * t)
theorem weightedMovingHeatMarkovKernel_col_integrable
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    Integrable (fun x => weightedMovingHeatMarkovKernel eta c t x y) := by
  let a : ℝ := y - (c - 2 * eta) * t
  have h := heatKernel_translated_integrable ht a
  refine h.congr (Eventually.of_forall fun x => ?_)
  change heatKernel t (a - x) =
    weightedMovingHeatMarkovKernel eta c t x y
  unfold weightedMovingHeatMarkovKernel
  rw [heatKernel_sub_comm]
  congr 1
  dsimp [a]
  ring
theorem weightedMovingHeatMarkovKernel_col_mass
    {t : ℝ} (ht : 0 < t) (eta c y : ℝ) :
    ∫ x : ℝ, weightedMovingHeatMarkovKernel eta c t x y = 1 := by
  have h := heatKernel_integral_translated ht
    (y - (c - 2 * eta) * t)
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  unfold weightedMovingHeatMarkovKernel
  rw [heatKernel_sub_comm]
  congr 1
  ring
/-- Operator bound 1.  The conjugated moving heat semigroup has norm at most
`exp ((eta²-c*eta)t)` on `L²`. -/
theorem weighted_moving_heat_L2eta_bounded
    {eta c t : ℝ} (ht : 0 < t)
    {q : ℝ → ℝ} (hq_meas : Measurable q)
    (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun x => weightedMovingHeatEta eta c t q x ^ 2) ∧
      (∫ x : ℝ, weightedMovingHeatEta eta c t q x ^ 2) ≤
        weightedMovingHeatGrowth eta c t ^ 2 *
          ∫ y : ℝ, q y ^ 2 := by
  have hcontract := markovKernel_signed_l2_contraction
    (weightedMovingHeatMarkovKernel eta c t) q
    (weightedMovingHeatMarkovKernel_measurable eta c t)
    (weightedMovingHeatMarkovKernel_nonneg ht eta c)
    (weightedMovingHeatMarkovKernel_row_integrable ht eta c)
    (weightedMovingHeatMarkovKernel_row_mass ht eta c)
    (weightedMovingHeatMarkovKernel_col_integrable ht eta c)
    (weightedMovingHeatMarkovKernel_col_mass ht eta c)
    hq_meas hq_sq
  let R : ℝ → ℝ := fun x =>
    ∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y * q y
  have hout : Integrable
      (fun x => weightedMovingHeatGrowth eta c t ^ 2 * R x ^ 2) :=
    hcontract.1.const_mul _
  refine ⟨?_, ?_⟩
  · simpa [weightedMovingHeatEta, R, mul_pow] using hout
  · calc
      (∫ x : ℝ, weightedMovingHeatEta eta c t q x ^ 2) =
          weightedMovingHeatGrowth eta c t ^ 2 *
            ∫ x : ℝ, R x ^ 2 := by
        simp only [weightedMovingHeatEta, R, mul_pow]
        rw [integral_const_mul]
      _ ≤ weightedMovingHeatGrowth eta c t ^ 2 *
          ∫ y : ℝ, q y ^ 2 :=
        mul_le_mul_of_nonneg_left hcontract.2 (sq_nonneg _)
def weightedMovingHeatGradientMarkovKernel
    (eta c t x y : ℝ) : ℝ :=
  Real.sqrt (Real.pi * t) *
    |deriv (fun z : ℝ => heatKernel t z)
      (x + (c - 2 * eta) * t - y)|
/-- The spatial derivative `∂x S_eta(t)`, in kernel form. -/
def weightedMovingHeatGradientEta
    (eta c t : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
    ∫ y : ℝ,
      deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * eta) * t - y) * q y
def weightedReactionDifference
    (p : CMParams) (eta : ℝ) (u₂ u₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (eta * x) *
    (reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x))
end Chemotaxis.Paper1
end
end


