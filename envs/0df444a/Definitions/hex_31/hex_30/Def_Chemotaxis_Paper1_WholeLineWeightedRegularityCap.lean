-- Prove2me | Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityCap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:12.302856+00:00
-- url     : https://prove2.me/theorems/3130caf0-0267-57aa-afc1-2fd742a18f6b
-- title:
--   Cap-conjugated heat kernels and Schur envelopes
-- statement:
--   For a cap $W_{\eta,R}$ on $\mathbb R$, define $w(x)=\sqrt{W_{\eta,R}(x)}$ and the conjugation ratio $\sqrt{W_{\eta,R}(x)/W_{\eta,R}(y)}$. The auxiliary identities give $w(x)>0$, $w(x)^2=W_{\eta,R}(x)$, and $(w(x)r)^2=W_{\eta,R}(x)|r|^2$ for real $r$. With $g_t$ denoting the whole-line heat kernel and $z=x+ct-y$, the conjugated heat, signed gradient, and absolute gradient kernels are respectively
--   $$
--   \frac{w(x)}{w(y)}g_t(z),\qquad \frac{w(x)}{w(y)}g_t'(z),\qquad \frac{w(x)}{w(y)}|g_t'(z)|.
--   $$
--   The heat envelope sums the normalized moving heat kernels at tilts $\eta$ and $-\eta$, each multiplied by its growth factor $A_{\theta}(c,t)$. If $P_{\theta}$ and $Q_{\theta}$ are the normalized moving heat and heat-gradient kernels, a single gradient envelope is $A_{\theta}(c,t)(Q_{\theta}/\sqrt{\pi t}+\rho P_{\theta})$, with associated mass coefficient $A_{\theta}(c,t)(1/\sqrt{\pi t}+\rho)$. The cap gradient envelope and its coefficient sum the two tilts with $\rho=\eta$. The heat mass coefficient is $A_{\eta}(c,t)+A_{-\eta}(c,t)$. Auxiliary Schur estimates bound the $L^2(\mathbb R)$ action of a measurable nonnegative kernel dominated by a measurable nonnegative integrable envelope of common row and column mass $C\ge0$, and the corresponding action of a measurable signed kernel whose absolute value is that dominated kernel, by the factor $C$.
--
--   The square-root cap converts the weighted quadratic quantity into an unweighted one. The envelopes and their mass coefficients supply the quantities for applying the Schur bounds to heat and heat-gradient terms.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityCap.lean, lines 78-932, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_77.hex_dc.Def_Chemotaxis_Paper1_Theorem12TentWeightFiniteness
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_Theorem12WeightedFiniteness
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Square-root cap ratio, the kernel conjugation factor. -/
def capWeightSqrtRatio (eta R x y : ℝ) : ℝ :=
  Real.sqrt (capWeight eta R x / capWeight eta R y)
/-- Square root of the cap, used to conjugate raw perturbations. -/
def capWeightSqrt (eta R x : ℝ) : ℝ :=
  Real.sqrt (capWeight eta R x)
theorem capWeightSqrt_pos (eta R x : ℝ) :
    0 < capWeightSqrt eta R x := by
  unfold capWeightSqrt
  exact Real.sqrt_pos.mpr (capWeight_pos eta R x)
theorem capWeightSqrt_sq (eta R x : ℝ) :
    capWeightSqrt eta R x ^ 2 = capWeight eta R x := by
  unfold capWeightSqrt
  exact Real.sq_sqrt (capWeight_pos eta R x).le
theorem capWeightSqrt_mul_sq_eq
    (eta R x r : ℝ) :
    (capWeightSqrt eta R x * r) ^ 2 =
      capWeight eta R x * |r| ^ 2 := by
  rw [mul_pow, capWeightSqrt_sq, sq_abs]
/-- Schur estimate for a nonnegative kernel dominated by a constant-mass
envelope. -/
theorem dominatedKernel_l2_contraction
    (K E : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    (hKE : ∀ x y, K x y ≤ E x y)
    (hE_meas : Measurable (Function.uncurry E))
    (hE_nn : ∀ x y, 0 ≤ E x y)
    (hErow_int : ∀ x, Integrable (E x))
    (hErow_mass : ∀ x, ∫ y : ℝ, E x y = C)
    (hEcol_int : ∀ y, Integrable (fun x => E x y))
    (hEcol_mass : ∀ y, ∫ x : ℝ, E x y = C)
    (hq_meas : Measurable q)
    (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun x => (∫ y : ℝ, K x y * |q y|) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, K x y * |q y|) ^ 2) ≤
        C ^ 2 * ∫ y : ℝ, q y ^ 2 := by
  let JE : ℝ × ℝ → ℝ := fun z => E z.1 z.2 * q z.2 ^ 2
  have hJE_meas : Measurable JE := by
    dsimp [JE]
    exact hE_meas.mul ((hq_meas.comp measurable_snd).pow_const 2)
  have hJE_int : Integrable JE (volume.prod volume) := by
    refine (integrable_prod_iff' hJE_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y => by
        have heq : (fun x => JE (x, y)) = fun x => q y ^ 2 * E x y := by
          funext x
          dsimp [JE]
          ring
        rw [heq]
        exact (hEcol_int y).const_mul (q y ^ 2)
    · have heq : (fun y => ∫ x : ℝ, ‖JE (x, y)‖) =
          fun y => C * q y ^ 2 := by
        funext y
        have hnorm : (fun x => ‖JE (x, y)‖) =
            fun x => q y ^ 2 * E x y := by
          funext x
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · dsimp [JE]
            ring
          · exact mul_nonneg (hE_nn x y) (sq_nonneg _)
        rw [hnorm, integral_const_mul, hEcol_mass]
        ring
      rw [heq]
      exact hq_sq.const_mul C
  let JK : ℝ × ℝ → ℝ := fun z => K z.1 z.2 * q z.2 ^ 2
  have hJK_meas : Measurable JK := by
    dsimp [JK]
    exact hK_meas.mul ((hq_meas.comp measurable_snd).pow_const 2)
  have hJK_int : Integrable JK (volume.prod volume) := by
    refine hJE_int.mono' hJK_meas.aestronglyMeasurable ?_
    filter_upwards with z
    change |K z.1 z.2 * q z.2 ^ 2| ≤ E z.1 z.2 * q z.2 ^ 2
    rw [abs_of_nonneg (mul_nonneg (hK_nn z.1 z.2) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hKE z.1 z.2) (sq_nonneg _)
  have hKrow_int : ∀ x, Integrable (K x) := by
    intro x
    have hKx : Measurable (K x) :=
      hK_meas.comp (measurable_const.prodMk measurable_id)
    refine (hErow_int x).mono' hKx.aestronglyMeasurable ?_
    filter_upwards with y
    change |K x y| ≤ E x y
    rw [abs_of_nonneg (hK_nn x y)]
    exact hKE x y
  have hKcol_int : ∀ y, Integrable (fun x => K x y) := by
    intro y
    have hKy : Measurable (fun x => K x y) :=
      hK_meas.comp (measurable_id.prodMk measurable_const)
    refine (hEcol_int y).mono' hKy.aestronglyMeasurable ?_
    filter_upwards with x
    change |K x y| ≤ E x y
    rw [abs_of_nonneg (hK_nn x y)]
    exact hKE x y
  have hKrow_mass : ∀ x, (∫ y : ℝ, K x y) ≤ C := by
    intro x
    rw [← hErow_mass x]
    exact integral_mono (hKrow_int x) (hErow_int x) (hKE x)
  have hKcol_mass : ∀ y, (∫ x : ℝ, K x y) ≤ C := by
    intro y
    rw [← hEcol_mass y]
    exact integral_mono (hKcol_int y) (hEcol_int y) (fun x => hKE x y)
  let T : ℝ → ℝ := fun x => ∫ y : ℝ, K x y * |q y|
  let R : ℝ → ℝ := fun x => ∫ y : ℝ, JK (x, y)
  have hT_strong : StronglyMeasurable T := by
    apply StronglyMeasurable.integral_prod_right
    exact (hK_meas.mul ((hq_meas.comp measurable_snd).abs)).stronglyMeasurable
  have hR_int : Integrable R := hJK_int.integral_prod_left
  have hpoint : ∀ᵐ x : ℝ ∂volume, T x ^ 2 ≤ C * R x := by
    filter_upwards [hJK_int.prod_right_ae] with x hx
    let f : ℝ → ℝ := fun y => Real.sqrt (K x y)
    let g : ℝ → ℝ := fun y => Real.sqrt (K x y) * |q y|
    have hf_sq : Integrable (fun y => f y ^ 2) := by
      refine (hKrow_int x).congr (Eventually.of_forall fun y => ?_)
      dsimp [f]
      exact (Real.sq_sqrt (hK_nn x y)).symm
    have hg_sq : Integrable (fun y => g y ^ 2) := by
      refine hx.congr (Eventually.of_forall fun y => ?_)
      dsimp [g, JK]
      rw [mul_pow, Real.sq_sqrt (hK_nn x y), sq_abs]
    have hf_mem : MemLp f 2 volume :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 hf_sq
    have hg_mem : MemLp g 2 volume :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 hg_sq
    have hfg : Integrable (fun y => |f y * g y|) := by
      have hmul : Integrable (f * g) := hf_mem.integrable_mul hg_mem
      simpa [Pi.mul_apply, Real.norm_eq_abs] using hmul.norm
    have hcs := sq_integral_abs_mul_le_global hf_sq hg_sq hfg
    have hleft : (∫ y : ℝ, |f y * g y|) = T x := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp [f, g, T]
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hK_nn x y)]
      exact abs_of_nonneg (mul_nonneg (hK_nn x y) (abs_nonneg _))
    have hfirst : (∫ y : ℝ, f y ^ 2) = ∫ y : ℝ, K x y := by
      apply integral_congr_ae
      filter_upwards with y
      exact Real.sq_sqrt (hK_nn x y)
    have hsecond : (∫ y : ℝ, g y ^ 2) = R x := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp [g, R, JK]
      rw [mul_pow, Real.sq_sqrt (hK_nn x y), sq_abs]
    rw [hleft, hfirst, hsecond] at hcs
    have hR0 : 0 ≤ R x := integral_nonneg fun y =>
      mul_nonneg (hK_nn x y) (sq_nonneg _)
    have hmass0 : 0 ≤ ∫ y : ℝ, K x y :=
      integral_nonneg (hK_nn x)
    nlinarith [hKrow_mass x]
  have hdom : Integrable (fun x => C * R x) := hR_int.const_mul C
  have hT_sq_int : Integrable (fun x => T x ^ 2) := by
    refine hdom.mono' (hT_strong.pow 2).aestronglyMeasurable ?_
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hmain : (∫ x : ℝ, T x ^ 2) ≤ C * ∫ x : ℝ, R x := by
    calc
      (∫ x : ℝ, T x ^ 2) ≤ ∫ x : ℝ, C * R x :=
        integral_mono_ae hT_sq_int hdom hpoint
      _ = C * ∫ x : ℝ, R x := integral_const_mul C R
  have hR_bound : (∫ x : ℝ, R x) ≤ C * ∫ y : ℝ, q y ^ 2 := by
    dsimp [R]
    rw [integral_integral_swap hJK_int]
    have hsec : Integrable (fun y => ∫ x : ℝ, JK (x, y)) :=
      hJK_int.integral_prod_right
    have hbound_int : Integrable (fun y => C * q y ^ 2) := hq_sq.const_mul C
    calc
      (∫ y : ℝ, ∫ x : ℝ, JK (x, y)) ≤
          ∫ y : ℝ, C * q y ^ 2 := by
        apply integral_mono hsec hbound_int
        intro y
        have heq : (∫ x : ℝ, JK (x, y)) =
            q y ^ 2 * ∫ x : ℝ, K x y := by
          have hfun : (fun x => JK (x, y)) =
              fun x => q y ^ 2 * K x y := by
            funext x
            dsimp [JK]
            ring
          rw [hfun, integral_const_mul]
        change (∫ x : ℝ, JK (x, y)) ≤ C * q y ^ 2
        rw [heq]
        nlinarith [hKcol_mass y, sq_nonneg (q y)]
      _ = C * ∫ y : ℝ, q y ^ 2 := integral_const_mul C _
  have hfinal : (∫ x : ℝ, T x ^ 2) ≤
      C ^ 2 * ∫ y : ℝ, q y ^ 2 := by
    calc
      (∫ x : ℝ, T x ^ 2) ≤ C * ∫ x : ℝ, R x := hmain
      _ ≤ C * (C * ∫ y : ℝ, q y ^ 2) :=
        mul_le_mul_of_nonneg_left hR_bound hC
      _ = C ^ 2 * ∫ y : ℝ, q y ^ 2 := by ring
  exact ⟨by simpa [T] using hT_sq_int, by simpa [T] using hfinal⟩
/-- Signed kernel whose absolute value is a dominated nonnegative kernel. -/
theorem absKernel_l2_contraction_of_dominated_envelope
    (L K E : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hL_meas : Measurable (Function.uncurry L))
    (hK_meas : Measurable (Function.uncurry K))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    (hLabs : ∀ x y, |L x y| = K x y)
    (hKE : ∀ x y, K x y ≤ E x y)
    (hE_meas : Measurable (Function.uncurry E))
    (hE_nn : ∀ x y, 0 ≤ E x y)
    (hErow_int : ∀ x, Integrable (E x))
    (hErow_mass : ∀ x, ∫ y : ℝ, E x y = C)
    (hEcol_int : ∀ y, Integrable (fun x => E x y))
    (hEcol_mass : ∀ y, ∫ x : ℝ, E x y = C)
    (hq_meas : Measurable q)
    (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun x => (∫ y : ℝ, L x y * q y) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, L x y * q y) ^ 2) ≤
        C ^ 2 * ∫ y : ℝ, q y ^ 2 := by
  have hpos := dominatedKernel_l2_contraction K E q C hC
    hK_meas hK_nn hKE hE_meas hE_nn hErow_int hErow_mass
    hEcol_int hEcol_mass hq_meas hq_sq
  let T : ℝ → ℝ := fun x => ∫ y : ℝ, K x y * |q y|
  let S : ℝ → ℝ := fun x => ∫ y : ℝ, L x y * q y
  have hSstrong : StronglyMeasurable S := by
    apply StronglyMeasurable.integral_prod_right
    exact (hL_meas.mul (hq_meas.comp measurable_snd)).stronglyMeasurable
  have hpoint : ∀ x, |S x| ≤ T x := by
    intro x
    dsimp [S, T]
    calc
      |∫ y : ℝ, L x y * q y| ≤
          ∫ y : ℝ, ‖L x y * q y‖ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y => L x y * q y)
      _ = ∫ y : ℝ, K x y * |q y| := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, hLabs]
  have hpointSq : ∀ x, S x ^ 2 ≤ T x ^ 2 := by
    intro x
    have hT0 : 0 ≤ T x := integral_nonneg fun y =>
      mul_nonneg (hK_nn x y) (abs_nonneg _)
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (S x)) hT0).2 (hpoint x)
  have hTint : Integrable (fun x => T x ^ 2) := by
    simpa [T] using hpos.1
  have hSint : Integrable (fun x => S x ^ 2) := by
    refine hTint.mono' (hSstrong.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpointSq x
  refine ⟨by simpa [S] using hSint, ?_⟩
  calc
    (∫ x : ℝ, S x ^ 2) ≤ ∫ x : ℝ, T x ^ 2 :=
      integral_mono hSint hTint hpointSq
    _ ≤ C ^ 2 * ∫ y : ℝ, q y ^ 2 := hpos.2
/-- Sum of the two exponentially tilted moving heat kernels. -/
def capHeatSchurEnvelope (eta c t x y : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
      weightedMovingHeatMarkovKernel eta c t x y +
    weightedMovingHeatGrowth (-eta) c t *
      weightedMovingHeatMarkovKernel (-eta) c t x y
def capHeatSchurMass (eta c t : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t +
    weightedMovingHeatGrowth (-eta) c t
/-- One tilted derivative envelope.  The `rho` term records the zero-order
term created by differentiating the exponential conjugation. -/
def tiltedHeatGradientSchurKernel
    (theta rho c t x y : ℝ) : ℝ :=
  weightedMovingHeatGrowth theta c t *
    (weightedMovingHeatGradientMarkovKernel theta c t x y /
        Real.sqrt (Real.pi * t) +
      rho * weightedMovingHeatMarkovKernel theta c t x y)
def tiltedHeatGradientSchurMass
    (theta rho c t : ℝ) : ℝ :=
  weightedMovingHeatGrowth theta c t *
    (1 / Real.sqrt (Real.pi * t) + rho)
/-- The two-tilt envelope for the cap-conjugated moving heat gradient. -/
def capHeatGradientSchurEnvelope (eta c t x y : ℝ) : ℝ :=
  tiltedHeatGradientSchurKernel eta eta c t x y +
    tiltedHeatGradientSchurKernel (-eta) eta c t x y
def capHeatGradientSchurMass (eta c t : ℝ) : ℝ :=
  tiltedHeatGradientSchurMass eta eta c t +
    tiltedHeatGradientSchurMass (-eta) eta c t
def capMovingHeatKernel (eta R c t x y : ℝ) : ℝ :=
  (capWeightSqrt eta R x / capWeightSqrt eta R y) *
    heatKernel t (x + c * t - y)
def capMovingHeatGradientKernel (eta R c t x y : ℝ) : ℝ :=
  (capWeightSqrt eta R x / capWeightSqrt eta R y) *
    deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)
def capMovingHeatGradientAbsKernel (eta R c t x y : ℝ) : ℝ :=
  (capWeightSqrt eta R x / capWeightSqrt eta R y) *
    |deriv (fun z : ℝ => heatKernel t z) (x + c * t - y)|
end Chemotaxis.Paper1
end
end


