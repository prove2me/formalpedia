-- Prove2me | Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:24:51.012066+00:00
-- url     : https://prove2.me/theorems/417037c8-4b65-5432-a31d-664c797764b5
-- title:
--   Conjugated moving heat operators on the whole line
-- statement:
--   For real weight exponent $\eta$ and speed $c$, the positive-time moving heat kernel after exponential conjugation defines a bounded real linear operator on $L^2(\mathbb R)$. Its output agrees almost everywhere with the kernel integral, which is measurable and square-integrable. The operator family is extended by the identity at time zero and by zero at negative times. With $G(t)$ denoting the scalar growth factor, the positive-time bound is
--   $$
--   \|S(t)z\|_2\le G(t)\|z\|_2,\qquad t>0,\quad z\in L^2(\mathbb R).
--   $$
--   For a bounded uniformly continuous datum $g$ with Lipschitz constant $C\ge0$, the bundle also defines the uniform-error majorant $G(t)(\|H(t)g-g\|_\infty+C|(c-2\eta)t|)+|G(t)-1|\|g\|_\infty$, where $H(t)$ is the unweighted heat family extended to all real times. A separate construction takes a measurable signed kernel with integrable absolute rows and columns of common mass $A\ge0$ and with every row integrable against each $L^2$ representative. The resulting integral operator has $L^2$ norm at most $A$. Auxiliary facts give the integral formula for the squared $L^2$ norm, square integrability of the positive-time Gaussian rows and their first and second spatial derivatives, and square integrability of bounded continuous absolutely integrable functions. The bundle also includes the generator and difference-quotient error kernels, their absolute masses and associated estimates, and the finite-horizon generator bound.
--
--   The heat family supplies the nonnegative-time weighted evolution on $L^2(\mathbb R)$. The signed-kernel construction turns absolute mass estimates for generator and error kernels into $L^2$ operator bounds.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityL2Semigroup.lean, lines 30-2513, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ab.hex_b7.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSecondDerivLinfty
import Definitions.hex_2c.hex_54.Def_Chemotaxis_Paper1_WholeLineCauchyBUCHeatContinuity
import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
/-- The conjugated moving heat kernel sends the canonical representative of
an `L²` class to another square-integrable measurable function. -/
theorem weightedMovingHeatEta_l2_data
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    AEStronglyMeasurable
        (weightedMovingHeatEta eta c t (Z : ℝ → ℝ)) volume ∧
      Integrable
        (fun x => weightedMovingHeatEta eta c t (Z : ℝ → ℝ) x ^ 2) ∧
      (∫ x : ℝ, weightedMovingHeatEta eta c t (Z : ℝ → ℝ) x ^ 2) ≤
        weightedMovingHeatGrowth eta c t ^ 2 *
          ∫ x : ℝ, (Z x) ^ 2 := by
  have hZmeas : Measurable (Z : ℝ → ℝ) :=
    (Lp.stronglyMeasurable Z).measurable
  have hZsq : Integrable (fun x : ℝ => (Z x) ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  have hout := weighted_moving_heat_L2eta_bounded
    (eta := eta) (c := c) ht hZmeas hZsq
  have hstrong : StronglyMeasurable
      (weightedMovingHeatEta eta c t (Z : ℝ → ℝ)) := by
    unfold weightedMovingHeatEta
    apply StronglyMeasurable.const_mul
    apply StronglyMeasurable.integral_prod_right
    exact ((weightedMovingHeatMarkovKernel_measurable eta c t).mul
      (hZmeas.comp measurable_snd)).stronglyMeasurable
  exact ⟨hstrong.aestronglyMeasurable, hout.1, hout.2⟩
/-- Positive-time conjugated moving heat flow on `L²`, before packaging
linearity and continuity. -/
def weightedMovingHeatL2Fun
    (eta c t : ℝ) (ht : 0 < t) (Z : WholeLineRealL2) : WholeLineRealL2 :=
  wholeLineRealL2OfSqIntegrable
    (weightedMovingHeatEta eta c t (Z : ℝ → ℝ))
    (weightedMovingHeatEta_l2_data ht Z).1
    (weightedMovingHeatEta_l2_data ht Z).2.1
/-- The positive-time `L²` lift has the expected concrete kernel
representative. -/
theorem weightedMovingHeatL2Fun_coe_ae
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    ((weightedMovingHeatL2Fun eta c t ht Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedMovingHeatEta eta c t (Z : ℝ → ℝ) := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae _ _ _
/-- A positive-time translated Gaussian row is in `L²`. -/
theorem weightedMovingHeatMarkovKernel_memLp_two
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (weightedMovingHeatMarkovKernel eta c t x) 2 volume := by
  have hsimpa := (heatKernel_translated_memLp (p := 2) ht (by norm_num)
            (x + (c - 2 * eta) * t)); simp only [ENNReal.ofReal_ofNat] at hsimpa ⊢; exact hsimpa
/-- A translated Gaussian row times an `L²` representative is integrable.
This justifies the ordinary Bochner-integral linearity used below. -/
theorem weightedMovingHeatMarkovKernel_mul_integrable
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) (Z : WholeLineRealL2) :
    Integrable
      (fun y => weightedMovingHeatMarkovKernel eta c t x y * Z y) volume := by
  have hmul := (weightedMovingHeatMarkovKernel_memLp_two
    (eta := eta) (c := c) ht x).integrable_mul (Lp.memLp Z)
  exact hmul
/-- The concrete positive-time heat lift is additive on `L²`. -/
theorem weightedMovingHeatL2Fun_add
    {eta c t : ℝ} (ht : 0 < t) (Z W : WholeLineRealL2) :
    weightedMovingHeatL2Fun eta c t ht (Z + W) =
      weightedMovingHeatL2Fun eta c t ht Z +
        weightedMovingHeatL2Fun eta c t ht W := by
  rw [Lp.ext_iff]
  have hZW : ((Z + W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun y => Z y + W y := Lp.coeFn_add Z W
  have hleft := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) ht (Z + W)
  have hrightZ := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) ht Z
  have hrightW := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) ht W
  have hright := Lp.coeFn_add
    (weightedMovingHeatL2Fun eta c t ht Z)
    (weightedMovingHeatL2Fun eta c t ht W)
  filter_upwards [hleft, hrightZ, hrightW, hright] with x hx hxZ hxW hxR
  rw [hx, hxR]
  change weightedMovingHeatEta eta c t ((Z + W : WholeLineRealL2) : ℝ → ℝ) x =
    ((weightedMovingHeatL2Fun eta c t ht Z : WholeLineRealL2) : ℝ → ℝ) x +
      ((weightedMovingHeatL2Fun eta c t ht W : WholeLineRealL2) : ℝ → ℝ) x
  rw [hxZ, hxW]
  unfold weightedMovingHeatEta
  rw [show (∫ y : ℝ,
        weightedMovingHeatMarkovKernel eta c t x y * (Z + W) y) =
      ∫ y : ℝ,
        weightedMovingHeatMarkovKernel eta c t x y * (Z y + W y) by
    apply integral_congr_ae
    filter_upwards [hZW] with y hy
    rw [hy]]
  rw [show (fun y : ℝ =>
      weightedMovingHeatMarkovKernel eta c t x y * (Z y + W y)) =
      (fun y => weightedMovingHeatMarkovKernel eta c t x y * Z y) +
        (fun y => weightedMovingHeatMarkovKernel eta c t x y * W y) by
    funext y
    simp only [Pi.add_apply]
    ring]
  have hadd :
      integral volume
        ((fun y : ℝ => weightedMovingHeatMarkovKernel eta c t x y * Z y) +
          (fun y : ℝ => weightedMovingHeatMarkovKernel eta c t x y * W y)) =
        (∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y * Z y) +
          ∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y * W y :=
    integral_add
      (weightedMovingHeatMarkovKernel_mul_integrable
        (eta := eta) (c := c) ht x Z)
      (weightedMovingHeatMarkovKernel_mul_integrable
        (eta := eta) (c := c) ht x W)
  rw [hadd]
  ring
/-- The concrete positive-time heat lift respects real scalar
multiplication. -/
theorem weightedMovingHeatL2Fun_smul
    {eta c t : ℝ} (ht : 0 < t) (a : ℝ) (Z : WholeLineRealL2) :
    weightedMovingHeatL2Fun eta c t ht (a • Z) =
      a • weightedMovingHeatL2Fun eta c t ht Z := by
  rw [Lp.ext_iff]
  have haZ : ((a • Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun y => a * Z y := by
    exact Lp.coeFn_smul a Z
  have hleft := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) ht (a • Z)
  have hrightZ := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) ht Z
  have hright := Lp.coeFn_smul a (weightedMovingHeatL2Fun eta c t ht Z)
  filter_upwards [hleft, hrightZ, hright] with x hx hxZ hxR
  rw [hx, hxR]
  change weightedMovingHeatEta eta c t ((a • Z : WholeLineRealL2) : ℝ → ℝ) x =
    a * ((weightedMovingHeatL2Fun eta c t ht Z : WholeLineRealL2) : ℝ → ℝ) x
  rw [hxZ]
  unfold weightedMovingHeatEta
  have hreplace :
      (∫ y : ℝ, weightedMovingHeatMarkovKernel eta c t x y * (a • Z) y) =
        ∫ y : ℝ, a *
          (weightedMovingHeatMarkovKernel eta c t x y * Z y) := by
    apply integral_congr_ae
    filter_upwards [haZ] with y hy
    rw [hy]
    ring
  rw [hreplace, integral_const_mul]
  ring
/-- Concrete integral formula for the square of the whole-line `L²` norm. -/
theorem wholeLineRealL2_norm_sq_eq_integral (Z : WholeLineRealL2) :
    ‖Z‖ ^ 2 = ∫ x : ℝ, Z x ^ 2 := by
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    Z Z (EventuallyEq.rfl) (EventuallyEq.rfl)
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [pow_two] using hinner.symm
/-- Sharp positive-time operator bound inherited from the concrete Schur
estimate. -/
theorem weightedMovingHeatL2Fun_norm_le
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Fun eta c t ht Z‖ ≤
      weightedMovingHeatGrowth eta c t * ‖Z‖ := by
  have houtSq :
      ‖weightedMovingHeatL2Fun eta c t ht Z‖ ^ 2 =
        ∫ x : ℝ, weightedMovingHeatEta eta c t (Z : ℝ → ℝ) x ^ 2 := by
    simpa only [weightedMovingHeatL2Fun] using
      wholeLineRealL2OfSqIntegrable_norm_sq
        (weightedMovingHeatEta eta c t (Z : ℝ → ℝ))
        (weightedMovingHeatEta_l2_data ht Z).1
        (weightedMovingHeatEta_l2_data ht Z).2.1
  have hraw := (weightedMovingHeatEta_l2_data
    (eta := eta) (c := c) ht Z).2.2
  rw [← wholeLineRealL2_norm_sq_eq_integral Z, ← houtSq] at hraw
  have hgrowth : 0 ≤ weightedMovingHeatGrowth eta c t :=
    Real.exp_nonneg _
  have hright : 0 ≤ weightedMovingHeatGrowth eta c t * ‖Z‖ :=
    mul_nonneg hgrowth (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  nlinarith
/-- The positive-time kernel operator as a real linear map. -/
def weightedMovingHeatL2LinearMap
    (eta c t : ℝ) (ht : 0 < t) :
    WholeLineRealL2 →ₗ[ℝ] WholeLineRealL2 where
  toFun := weightedMovingHeatL2Fun eta c t ht
  map_add' := weightedMovingHeatL2Fun_add ht
  map_smul' := weightedMovingHeatL2Fun_smul ht
/-- The positive-time conjugated moving heat operator on whole-line `L²`. -/
def weightedMovingHeatL2CLM
    (eta c t : ℝ) (ht : 0 < t) :
    WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
  (weightedMovingHeatL2LinearMap eta c t ht).mkContinuous
    (weightedMovingHeatGrowth eta c t)
    (weightedMovingHeatL2Fun_norm_le ht)
@[simp]
theorem weightedMovingHeatL2CLM_apply
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    weightedMovingHeatL2CLM eta c t ht Z =
      weightedMovingHeatL2Fun eta c t ht Z := rfl
/-- Totalized semigroup family: identity at time zero, the concrete heat
operator at positive time, and zero at negative time.  Only its restriction
to nonnegative time is used by the cancellation argument. -/
def weightedMovingHeatL2Semigroup (eta c t : ℝ) :
    WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
  if ht : 0 < t then weightedMovingHeatL2CLM eta c t ht
  else if t = 0 then 1 else 0
@[simp]
theorem weightedMovingHeatL2Semigroup_zero (eta c : ℝ) :
    weightedMovingHeatL2Semigroup eta c 0 = 1 := by
  simp [weightedMovingHeatL2Semigroup]
/-- A scalar majorant for the uniform error on a Lipschitz BUC datum. -/
def weightedMovingHeatBUCErrorBound
    (eta c : ℝ) (C : NNReal) (g : WholeLineBUC) (t : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
      (dist (wholeLineHeatBUCTotal t g) g +
        (C : ℝ) * |(c - 2 * eta) * t|) +
    |weightedMovingHeatGrowth eta c t - 1| * ‖g‖
/-- Concrete data for a signed integral kernel with equal absolute row and
column masses.  The final field is deliberately explicit: it is precisely
what licenses pointwise integral linearity on chosen `L²` representatives.
For the Gaussian derivative kernels it follows from their own `L²` row
bounds. -/
structure WholeLineL2SchurKernelData (L : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  mass_nonneg : 0 ≤ C
  kernel_measurable : Measurable (Function.uncurry L)
  absKernel_measurable : Measurable (Function.uncurry (fun x y => |L x y|))
  abs_row_integrable : ∀ x, Integrable (fun y => |L x y|) volume
  abs_row_mass : ∀ x, ∫ y : ℝ, |L x y| = C
  abs_col_integrable : ∀ y, Integrable (fun x => |L x y|) volume
  abs_col_mass : ∀ y, ∫ x : ℝ, |L x y| = C
  row_mul_l2_integrable : ∀ x (Z : WholeLineRealL2),
    Integrable (fun y => L x y * Z y) volume
theorem WholeLineL2SchurKernelData.output_l2_data
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) (Z : WholeLineRealL2) :
    AEStronglyMeasurable (fun x => ∫ y : ℝ, L x y * Z y) volume ∧
      Integrable (fun x => (∫ y : ℝ, L x y * Z y) ^ 2) volume ∧
      (∫ x : ℝ, (∫ y : ℝ, L x y * Z y) ^ 2) ≤
        C ^ 2 * ∫ y : ℝ, Z y ^ 2 := by
  have hZmeas : Measurable (Z : ℝ → ℝ) :=
    (Lp.stronglyMeasurable Z).measurable
  have hZsq : Integrable (fun y : ℝ => Z y ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  have hbound := absKernel_l2_contraction_of_dominated_envelope
    L (fun x y => |L x y|) (fun x y => |L x y|) (Z : ℝ → ℝ) C
    hK.mass_nonneg hK.kernel_measurable hK.absKernel_measurable
    (fun _ _ => abs_nonneg _) (fun _ _ => rfl) (fun _ _ => le_rfl)
    hK.absKernel_measurable (fun _ _ => abs_nonneg _)
    hK.abs_row_integrable hK.abs_row_mass
    hK.abs_col_integrable hK.abs_col_mass hZmeas hZsq
  have hstrong : StronglyMeasurable (fun x => ∫ y : ℝ, L x y * Z y) := by
    apply StronglyMeasurable.integral_prod_right
    exact (hK.kernel_measurable.mul
      (hZmeas.comp measurable_snd)).stronglyMeasurable
  exact ⟨hstrong.aestronglyMeasurable, hbound.1, hbound.2⟩
/-- The `L²` lift of a signed Schur kernel. -/
def WholeLineL2SchurKernelData.toL2Fun
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) (Z : WholeLineRealL2) :
    WholeLineRealL2 :=
  wholeLineRealL2OfSqIntegrable
    (fun x => ∫ y : ℝ, L x y * Z y)
    (hK.output_l2_data Z).1 (hK.output_l2_data Z).2.1
theorem WholeLineL2SchurKernelData.toL2Fun_coe_ae
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) (Z : WholeLineRealL2) :
    ((hK.toL2Fun Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ y : ℝ, L x y * Z y := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae _ _ _
theorem WholeLineL2SchurKernelData.toL2Fun_add
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) (Z W : WholeLineRealL2) :
    hK.toL2Fun (Z + W) = hK.toL2Fun Z + hK.toL2Fun W := by
  rw [Lp.ext_iff]
  have hZW : ((Z + W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun y => Z y + W y := Lp.coeFn_add Z W
  have hleft := hK.toL2Fun_coe_ae (Z + W)
  have hrightZ := hK.toL2Fun_coe_ae Z
  have hrightW := hK.toL2Fun_coe_ae W
  have hright := Lp.coeFn_add (hK.toL2Fun Z) (hK.toL2Fun W)
  filter_upwards [hleft, hrightZ, hrightW, hright] with x hx hxZ hxW hxR
  rw [hx, hxR]
  change (∫ y : ℝ, L x y * (Z + W) y) =
    ((hK.toL2Fun Z : WholeLineRealL2) : ℝ → ℝ) x +
      ((hK.toL2Fun W : WholeLineRealL2) : ℝ → ℝ) x
  rw [hxZ, hxW]
  rw [show (∫ y : ℝ, L x y * (Z + W) y) =
      ∫ y : ℝ, L x y * (Z y + W y) by
    apply integral_congr_ae
    filter_upwards [hZW] with y hy
    rw [hy]]
  have hadd := integral_add (hK.row_mul_l2_integrable x Z)
    (hK.row_mul_l2_integrable x W)
  rw [show (fun y : ℝ => L x y * (Z y + W y)) =
      (fun y => L x y * Z y) + (fun y => L x y * W y) by
    funext y
    simp only [Pi.add_apply]
    ring]
  exact hadd
theorem WholeLineL2SchurKernelData.toL2Fun_smul
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) (a : ℝ) (Z : WholeLineRealL2) :
    hK.toL2Fun (a • Z) = a • hK.toL2Fun Z := by
  rw [Lp.ext_iff]
  have haZ : ((a • Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun y => a * Z y := by
    exact Lp.coeFn_smul a Z
  have hleft := hK.toL2Fun_coe_ae (a • Z)
  have hrightZ := hK.toL2Fun_coe_ae Z
  have hright := Lp.coeFn_smul a (hK.toL2Fun Z)
  filter_upwards [hleft, hrightZ, hright] with x hx hxZ hxR
  rw [hx, hxR]
  change (∫ y : ℝ, L x y * (a • Z) y) =
    a * ((hK.toL2Fun Z : WholeLineRealL2) : ℝ → ℝ) x
  rw [hxZ]
  rw [show (∫ y : ℝ, L x y * (a • Z) y) =
      ∫ y : ℝ, a * (L x y * Z y) by
    apply integral_congr_ae
    filter_upwards [haZ] with y hy
    rw [hy]
    ring]
  rw [integral_const_mul]
theorem WholeLineL2SchurKernelData.toL2Fun_norm_le
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) (Z : WholeLineRealL2) :
    ‖hK.toL2Fun Z‖ ≤ C * ‖Z‖ := by
  have houtSq : ‖hK.toL2Fun Z‖ ^ 2 =
      ∫ x : ℝ, (∫ y : ℝ, L x y * Z y) ^ 2 := by
    simpa only [WholeLineL2SchurKernelData.toL2Fun] using
      wholeLineRealL2OfSqIntegrable_norm_sq
        (fun x => ∫ y : ℝ, L x y * Z y)
        (hK.output_l2_data Z).1 (hK.output_l2_data Z).2.1
  have hraw := (hK.output_l2_data Z).2.2
  rw [← wholeLineRealL2_norm_sq_eq_integral Z, ← houtSq] at hraw
  have hright : 0 ≤ C * ‖Z‖ :=
    mul_nonneg hK.mass_nonneg (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  nlinarith
/-- The continuous `L²` operator associated with signed Schur-kernel
data. -/
def WholeLineL2SchurKernelData.toCLM
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) :
    WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
  ({ toFun := hK.toL2Fun
     map_add' := hK.toL2Fun_add
     map_smul' := hK.toL2Fun_smul } :
      WholeLineRealL2 →ₗ[ℝ] WholeLineRealL2).mkContinuous C hK.toL2Fun_norm_le
/-- An absolutely integrable continuous function with a uniform pointwise
bound belongs to `L²`. -/
theorem memLp_two_of_continuous_of_abs_integrable_of_bound
    {f : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hfcont : Continuous f) (hfabs : Integrable (fun x => |f x|) volume)
    (hbound : ∀ x, |f x| ≤ M) : MemLp f 2 volume := by
  have hdom : Integrable (fun x => M * |f x|) volume := hfabs.const_mul M
  have hsq : Integrable (fun x => f x ^ 2) volume := by
    refine hdom.mono' (hfcont.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      f x ^ 2 = |f x| * |f x| := by rw [← sq_abs, pow_two]
      _ ≤ M * |f x| :=
        mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
  exact (memLp_two_iff_integrable_sq hfcont.aestronglyMeasurable).2 hsq
/-- Positive-time heat-gradient rows belong to `L²`. -/
theorem heatKernel_deriv_memLp_two {t : ℝ} (ht : 0 < t) :
    MemLp (fun x : ℝ => deriv (fun z : ℝ => heatKernel t z) x) 2 volume := by
  let M : ℝ :=
    ((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
      (Real.sqrt (1 / (4 * t)))⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  exact memLp_two_of_continuous_of_abs_integrable_of_bound hM
    (Chemotaxis.IntervalNeumannFullKernel.continuous_deriv_heatKernel ht)
    (heatKernel_deriv_abs_integrable ht)
    (heatKernel_deriv_pointwise_bound ht)
/-- Positive-time heat-Hessian rows belong to `L²`. -/
theorem heatKernel_secondDeriv_memLp_two {t : ℝ} (ht : 0 < t) :
    MemLp
      (fun x : ℝ => deriv (fun u : ℝ =>
        deriv (fun z : ℝ => heatKernel t z) u) x) 2 volume := by
  let M := Chemotaxis.IntervalNeumannFullKernel.heatHessPointwiseBound t
  have hM : 0 ≤ M :=
    Chemotaxis.IntervalNeumannFullKernel.heatHessPointwiseBound_nonneg ht
  apply memLp_two_of_continuous_of_abs_integrable_of_bound hM
    (Chemotaxis.IntervalNeumannFullKernel.continuous_secondDeriv_heatKernel ht)
    (Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht)
  intro x
  have hraw := Chemotaxis.IntervalNeumannFullKernel.abs_secondDeriv_heatKernel_le ht x
  refine hraw.trans ?_
  have hexp : Real.exp (-x ^ 2 / (4 * (2 * t))) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hden : 0 ≤ 4 * (2 * t) := by positivity
    have hq : 0 ≤ x ^ 2 / (4 * (2 * t)) := div_nonneg (sq_nonneg _) hden
    calc
      -x ^ 2 / (4 * (2 * t)) = -(x ^ 2 / (4 * (2 * t))) := by ring
      _ ≤ 0 := neg_nonpos.mpr hq
  exact mul_le_of_le_one_right hM hexp
/-- The scalar kernel of the time derivative of the conjugated moving heat
flow. -/
def weightedMovingHeatGeneratorBase (eta c t z : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
    (deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z +
      (c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z +
      (eta ^ 2 - c * eta) * heatKernel t z)
/-- Integral-kernel form of the positive-time conjugated heat generator. -/
def weightedMovingHeatGeneratorKernel (eta c t x y : ℝ) : ℝ :=
  weightedMovingHeatGeneratorBase eta c t
    (x + (c - 2 * eta) * t - y)
/-- Absolute row/column mass of the generator kernel. -/
def weightedMovingHeatGeneratorMass (eta c t : ℝ) : ℝ :=
  ∫ z : ℝ, |weightedMovingHeatGeneratorBase eta c t z|
/-- Explicit `L¹` mass majorant for the generator kernel. -/
def weightedMovingHeatGeneratorMassBound (eta c t : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
    ((5 * Real.sqrt 2 / 2) * t ^ (-(1 : ℝ)) +
      |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi * t)) +
      |eta ^ 2 - c * eta|)
theorem weightedMovingHeatGeneratorBase_continuous
    {eta c t : ℝ} (ht : 0 < t) :
    Continuous (weightedMovingHeatGeneratorBase eta c t) := by
  have h2 :=
    Chemotaxis.IntervalNeumannFullKernel.continuous_secondDeriv_heatKernel ht
  have h1 := Chemotaxis.IntervalNeumannFullKernel.continuous_deriv_heatKernel ht
  have h0 : Continuous (heatKernel t) := by
    unfold heatKernel
    fun_prop
  unfold weightedMovingHeatGeneratorBase
  exact continuous_const.mul
    ((h2.add (continuous_const.mul h1)).add (continuous_const.mul h0))
theorem weightedMovingHeatGeneratorBase_integrable
    {eta c t : ℝ} (ht : 0 < t) :
    Integrable (weightedMovingHeatGeneratorBase eta c t) volume := by
  have h2 : Integrable
      (fun z : ℝ => deriv (fun u : ℝ =>
        deriv (fun w : ℝ => heatKernel t w) u) z) volume := by
    have hmeas : AEStronglyMeasurable
        (fun z : ℝ => deriv (fun u : ℝ =>
          deriv (fun w : ℝ => heatKernel t w) u) z) volume :=
      (IntervalNeumannFullKernel.continuous_secondDeriv_heatKernel ht).aestronglyMeasurable
    apply (integrable_norm_iff hmeas).mp
    simpa only [Real.norm_eq_abs] using
      (Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht)
  have h1 : Integrable
      (fun z : ℝ => deriv (fun w : ℝ => heatKernel t w) z) volume :=
    heatKernel_deriv_integrable ht
  have h0 : Integrable (heatKernel t) volume := heatKernel_integrable ht
  exact ((h2.add (h1.const_mul (c - 2 * eta))).add
            (h0.const_mul (eta ^ 2 - c * eta))).const_mul
              (weightedMovingHeatGrowth eta c t)
theorem weightedMovingHeatGeneratorBase_abs_integrable
    {eta c t : ℝ} (ht : 0 < t) :
    Integrable (fun z => |weightedMovingHeatGeneratorBase eta c t z|) volume := by
  simpa only [Real.norm_eq_abs] using
    (weightedMovingHeatGeneratorBase_integrable (eta := eta) (c := c) ht).norm
theorem weightedMovingHeatGeneratorBase_memLp_two
    {eta c t : ℝ} (ht : 0 < t) :
    MemLp (weightedMovingHeatGeneratorBase eta c t) 2 volume := by
  have h2 := heatKernel_secondDeriv_memLp_two ht
  have h1 := heatKernel_deriv_memLp_two ht
  have h0 : MemLp (heatKernel t) 2 volume := by
    simpa using heatKernel_memLp (p := 2) ht (by norm_num)
  exact ((h2.add (h1.const_mul (c - 2 * eta))).add
            (h0.const_mul (eta ^ 2 - c * eta))).const_mul
              (weightedMovingHeatGrowth eta c t)
theorem weightedMovingHeatGeneratorKernel_measurable
    {eta c t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry
      (weightedMovingHeatGeneratorKernel eta c t)) := by
  have hb := (weightedMovingHeatGeneratorBase_continuous
    (eta := eta) (c := c) ht).measurable
  unfold weightedMovingHeatGeneratorKernel Function.uncurry
  exact hb.comp (by fun_prop)
theorem weightedMovingHeatGeneratorKernel_abs_measurable
    {eta c t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry
      (fun x y => |weightedMovingHeatGeneratorKernel eta c t x y|)) := by
  exact (weightedMovingHeatGeneratorKernel_measurable
    (eta := eta) (c := c) ht).abs
theorem weightedMovingHeatGeneratorKernel_abs_row_integrable
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable
      (fun y => |weightedMovingHeatGeneratorKernel eta c t x y|) volume := by
  let a := x + (c - 2 * eta) * t
  have hbase := weightedMovingHeatGeneratorBase_abs_integrable
    (eta := eta) (c := c) ht
  have htrans := hbase.comp_neg.comp_add_right (-a)
  convert htrans using 1
  ext y
  unfold weightedMovingHeatGeneratorKernel
  dsimp [a]
  congr 2
  ring
theorem weightedMovingHeatGeneratorKernel_abs_row_mass
    {eta c t : ℝ} (_ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, |weightedMovingHeatGeneratorKernel eta c t x y|) =
      weightedMovingHeatGeneratorMass eta c t := by
  let a := x + (c - 2 * eta) * t
  let G : ℝ → ℝ := fun z => |weightedMovingHeatGeneratorBase eta c t z|
  calc
    (∫ y : ℝ, |weightedMovingHeatGeneratorKernel eta c t x y|) =
        ∫ y : ℝ, G (-(y - a)) := by
      apply integral_congr_ae
      filter_upwards with y
      unfold weightedMovingHeatGeneratorKernel
      dsimp [G, a]
      congr 2
      ring
    _ = ∫ q : ℝ, G (-q) :=
      integral_sub_right_eq_self (fun q => G (-q)) a
    _ = ∫ z : ℝ, G z := integral_neg_eq_self G volume
    _ = weightedMovingHeatGeneratorMass eta c t := rfl
theorem weightedMovingHeatGeneratorKernel_abs_col_integrable
    {eta c t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable
      (fun x => |weightedMovingHeatGeneratorKernel eta c t x y|) volume := by
  have hbase := weightedMovingHeatGeneratorBase_abs_integrable
    (eta := eta) (c := c) ht
  have htrans := hbase.comp_add_right ((c - 2 * eta) * t - y)
  convert htrans using 1
  ext x
  unfold weightedMovingHeatGeneratorKernel
  congr 2
  ring
theorem weightedMovingHeatGeneratorKernel_abs_col_mass
    {eta c t : ℝ} (_ht : 0 < t) (y : ℝ) :
    (∫ x : ℝ, |weightedMovingHeatGeneratorKernel eta c t x y|) =
      weightedMovingHeatGeneratorMass eta c t := by
  let G : ℝ → ℝ := fun z => |weightedMovingHeatGeneratorBase eta c t z|
  calc
    (∫ x : ℝ, |weightedMovingHeatGeneratorKernel eta c t x y|) =
        ∫ x : ℝ, G (x + ((c - 2 * eta) * t - y)) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold weightedMovingHeatGeneratorKernel
      dsimp [G]
      congr 2
      ring
    _ = ∫ z : ℝ, G z := integral_add_right_eq_self _ _
    _ = weightedMovingHeatGeneratorMass eta c t := rfl
theorem weightedMovingHeatGeneratorKernel_row_memLp_two
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (weightedMovingHeatGeneratorKernel eta c t x) 2 volume := by
  let a := x + (c - 2 * eta) * t
  have hmpNeg : MeasurePreserving (fun y : ℝ => -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hmpAdd : MeasurePreserving (fun y : ℝ => a + y) volume volume :=
    measurePreserving_add_left volume a
  have hcomp := (weightedMovingHeatGeneratorBase_memLp_two
    (eta := eta) (c := c) ht).comp_measurePreserving (hmpAdd.comp hmpNeg)
  exact hcomp
theorem weightedMovingHeatGeneratorKernel_row_mul_l2_integrable
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) (Z : WholeLineRealL2) :
    Integrable
      (fun y => weightedMovingHeatGeneratorKernel eta c t x y * Z y) volume := by
  have hmul := (weightedMovingHeatGeneratorKernel_row_memLp_two
    (eta := eta) (c := c) ht x).integrable_mul (Lp.memLp Z)
  exact hmul
theorem weightedMovingHeatGeneratorMass_nonneg (eta c t : ℝ) :
    0 ≤ weightedMovingHeatGeneratorMass eta c t := by
  exact integral_nonneg fun _ => abs_nonneg _
/-- Concrete Schur data for the positive-time generator kernel. -/
theorem weightedMovingHeatGeneratorSchurData
    (eta c t : ℝ) (ht : 0 < t) :
    WholeLineL2SchurKernelData
      (weightedMovingHeatGeneratorKernel eta c t)
      (weightedMovingHeatGeneratorMass eta c t) where
  mass_nonneg := weightedMovingHeatGeneratorMass_nonneg eta c t
  kernel_measurable := weightedMovingHeatGeneratorKernel_measurable ht
  absKernel_measurable := weightedMovingHeatGeneratorKernel_abs_measurable ht
  abs_row_integrable := weightedMovingHeatGeneratorKernel_abs_row_integrable ht
  abs_row_mass := weightedMovingHeatGeneratorKernel_abs_row_mass ht
  abs_col_integrable := weightedMovingHeatGeneratorKernel_abs_col_integrable ht
  abs_col_mass := weightedMovingHeatGeneratorKernel_abs_col_mass ht
  row_mul_l2_integrable := weightedMovingHeatGeneratorKernel_row_mul_l2_integrable ht
/-- Positive-time generator-smoothed heat operator on whole-line `L²`. -/
def weightedMovingHeatGeneratorL2CLM
    (eta c t : ℝ) (ht : 0 < t) :
    WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
  (weightedMovingHeatGeneratorSchurData eta c t ht).toCLM
/-- An explicit horizon-dependent coefficient for the positive-time
generator bound.  Its three summands respectively control the Gaussian
Hessian, drift-gradient, and zeroth-order conjugation terms. -/
def weightedMovingHeatGeneratorHorizonConst (eta c h : ℝ) : ℝ :=
  Real.exp (|eta ^ 2 - c * eta| * h) *
    ((5 * Real.sqrt 2 / 2) +
      |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
      |eta ^ 2 - c * eta| * h)
/-- Totalized generator family.  The singular cancellation argument only
uses positive times, but this packaging gives it a proof-independent map
`ℝ → (L² →L L²)`. -/
def weightedMovingHeatL2Generator (eta c r : ℝ) :
    WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
  if hr : 0 < r then weightedMovingHeatGeneratorL2CLM eta c r hr else 0
/-- Translation-invariant scalar kernel underlying the weighted moving heat
semigroup. -/
def weightedMovingHeatFullKernel (eta c t z : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
    heatKernel t (z + (c - 2 * eta) * t)
/-- Scalar translation kernel measuring the error between the time slope and
the positive-time generator. -/
def weightedMovingHeatFullKernelSlopeError
    (eta c t s z : ℝ) : ℝ :=
  slope (fun q => weightedMovingHeatFullKernel eta c q z) t s -
    weightedMovingHeatGeneratorBase eta c t
      (z + (c - 2 * eta) * t)
def weightedMovingHeatFullKernelSlopeErrorMass
    (eta c t s : ℝ) : ℝ :=
  ∫ z : ℝ, |weightedMovingHeatFullKernelSlopeError eta c t s z|
theorem weightedMovingHeatFullKernel_continuous
    {eta c t : ℝ} (ht : 0 < t) :
    Continuous (weightedMovingHeatFullKernel eta c t) := by
  have _ := ht
  unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
  fun_prop
theorem weightedMovingHeatFullKernel_integrable
    {eta c t : ℝ} (ht : 0 < t) :
    Integrable (weightedMovingHeatFullKernel eta c t) volume := by
  have hshift := (heatKernel_integrable ht).comp_add_right
    ((c - 2 * eta) * t)
  exact hshift.const_mul (weightedMovingHeatGrowth eta c t)
theorem weightedMovingHeatFullKernelSlopeError_integrable
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Integrable (weightedMovingHeatFullKernelSlopeError eta c t s) volume := by
  have hBs := weightedMovingHeatFullKernel_integrable
    (eta := eta) (c := c) hs
  have hBt := weightedMovingHeatFullKernel_integrable
    (eta := eta) (c := c) ht
  have hG := (weightedMovingHeatGeneratorBase_integrable
    (eta := eta) (c := c) ht).comp_add_right ((c - 2 * eta) * t)
  have hraw := ((hBs.sub hBt).const_mul ((s - t)⁻¹)).sub hG
  exact hraw
theorem weightedMovingHeatFullKernelSlopeError_abs_integrable
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Integrable
      (fun z => |weightedMovingHeatFullKernelSlopeError eta c t s z|) volume := by
  simpa only [Real.norm_eq_abs] using
    (weightedMovingHeatFullKernelSlopeError_integrable
      (eta := eta) (c := c) ht hs).norm
theorem weightedMovingHeatFullKernelSlopeErrorMass_nonneg
    (eta c t s : ℝ) :
    0 ≤ weightedMovingHeatFullKernelSlopeErrorMass eta c t s :=
  integral_nonneg fun _ => abs_nonneg _
/-- Translation-invariant two-variable kernel associated with the scalar
slope error. -/
def weightedMovingHeatSlopeErrorKernel
    (eta c t s x y : ℝ) : ℝ :=
  weightedMovingHeatFullKernelSlopeError eta c t s (x - y)
theorem weightedMovingHeatSlopeErrorKernel_measurable
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Measurable (Function.uncurry
      (weightedMovingHeatSlopeErrorKernel eta c t s)) := by
  have hBs := weightedMovingHeatFullKernel_continuous
    (eta := eta) (c := c) hs
  have hBt := weightedMovingHeatFullKernel_continuous
    (eta := eta) (c := c) ht
  have hshift : Continuous (fun z : ℝ => z + (c - 2 * eta) * t) := by
    fun_prop
  have hG := (weightedMovingHeatGeneratorBase_continuous
    (eta := eta) (c := c) ht).comp hshift
  have herr : Continuous (weightedMovingHeatFullKernelSlopeError eta c t s) := by
    unfold weightedMovingHeatFullKernelSlopeError
    simp only [slope_def_module, smul_eq_mul]
    exact (continuous_const.mul (hBs.sub hBt)).sub hG
  unfold weightedMovingHeatSlopeErrorKernel Function.uncurry
  exact herr.measurable.comp (by fun_prop)
theorem weightedMovingHeatSlopeErrorKernel_abs_measurable
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Measurable (Function.uncurry
      (fun x y => |weightedMovingHeatSlopeErrorKernel eta c t s x y|)) :=
  (weightedMovingHeatSlopeErrorKernel_measurable
    (eta := eta) (c := c) ht hs).abs
theorem weightedMovingHeatSlopeErrorKernel_abs_row_integrable
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : ℝ) :
    Integrable
      (fun y => |weightedMovingHeatSlopeErrorKernel eta c t s x y|) volume := by
  have hbase := weightedMovingHeatFullKernelSlopeError_abs_integrable
    (eta := eta) (c := c) ht hs
  have htrans := hbase.comp_neg.comp_add_right (-x)
  convert htrans using 1
  ext y
  unfold weightedMovingHeatSlopeErrorKernel
  congr 2
  ring
theorem weightedMovingHeatSlopeErrorKernel_abs_row_mass
    {eta c t s : ℝ} (_ht : 0 < t) (_hs : 0 < s) (x : ℝ) :
    (∫ y : ℝ, |weightedMovingHeatSlopeErrorKernel eta c t s x y|) =
      weightedMovingHeatFullKernelSlopeErrorMass eta c t s := by
  let F : ℝ → ℝ := fun z =>
    |weightedMovingHeatFullKernelSlopeError eta c t s z|
  calc
    (∫ y : ℝ, |weightedMovingHeatSlopeErrorKernel eta c t s x y|) =
        ∫ y : ℝ, F (-(y - x)) := by
      apply integral_congr_ae
      filter_upwards with y
      unfold weightedMovingHeatSlopeErrorKernel
      dsimp [F]
      congr 2
      ring
    _ = ∫ q : ℝ, F (-q) := integral_sub_right_eq_self (fun q => F (-q)) x
    _ = ∫ z : ℝ, F z := integral_neg_eq_self F volume
    _ = weightedMovingHeatFullKernelSlopeErrorMass eta c t s := rfl
theorem weightedMovingHeatSlopeErrorKernel_abs_col_integrable
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) (y : ℝ) :
    Integrable
      (fun x => |weightedMovingHeatSlopeErrorKernel eta c t s x y|) volume := by
  have hbase := weightedMovingHeatFullKernelSlopeError_abs_integrable
    (eta := eta) (c := c) ht hs
  have htrans := hbase.comp_add_right (-y)
  convert htrans using 1
  funext x
  simp only [weightedMovingHeatSlopeErrorKernel, sub_eq_add_neg]
theorem weightedMovingHeatSlopeErrorKernel_abs_col_mass
    {eta c t s : ℝ} (_ht : 0 < t) (_hs : 0 < s) (y : ℝ) :
    (∫ x : ℝ, |weightedMovingHeatSlopeErrorKernel eta c t s x y|) =
      weightedMovingHeatFullKernelSlopeErrorMass eta c t s := by
  let F : ℝ → ℝ := fun z =>
    |weightedMovingHeatFullKernelSlopeError eta c t s z|
  calc
    (∫ x : ℝ, |weightedMovingHeatSlopeErrorKernel eta c t s x y|) =
        ∫ x : ℝ, F (x + (-y)) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold weightedMovingHeatSlopeErrorKernel
      dsimp [F]
      congr 2
    _ = ∫ z : ℝ, F z := integral_add_right_eq_self _ _
    _ = weightedMovingHeatFullKernelSlopeErrorMass eta c t s := rfl
theorem weightedMovingHeatFullKernel_mul_l2_integrable
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) (Z : WholeLineRealL2) :
    Integrable
      (fun y => weightedMovingHeatFullKernel eta c t (x - y) * Z y) volume := by
  have hraw := (weightedMovingHeatMarkovKernel_mul_integrable
    (eta := eta) (c := c) ht x Z).const_mul
      (weightedMovingHeatGrowth eta c t)
  convert hraw using 1
  ext y
  simp only [weightedMovingHeatFullKernel, weightedMovingHeatMarkovKernel,
    mul_assoc]
  congr 3
  ring
theorem weightedMovingHeatSlopeErrorKernel_row_mul_l2_integrable
    {eta c t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : ℝ)
    (Z : WholeLineRealL2) :
    Integrable
      (fun y => weightedMovingHeatSlopeErrorKernel eta c t s x y * Z y) volume := by
  have hBs := weightedMovingHeatFullKernel_mul_l2_integrable
    (eta := eta) (c := c) hs x Z
  have hBt := weightedMovingHeatFullKernel_mul_l2_integrable
    (eta := eta) (c := c) ht x Z
  have hG := weightedMovingHeatGeneratorKernel_row_mul_l2_integrable
    (eta := eta) (c := c) ht x Z
  have hraw := ((hBs.sub hBt).const_mul ((s - t)⁻¹)).sub hG
  convert hraw using 1
  ext y
  unfold weightedMovingHeatSlopeErrorKernel
    weightedMovingHeatFullKernelSlopeError
    weightedMovingHeatGeneratorKernel
  simp only [slope_def_module, smul_eq_mul, Pi.sub_apply]
  ring_nf
/-- Concrete Schur data for the difference-quotient error kernel. -/
theorem weightedMovingHeatSlopeErrorSchurData
    (eta c t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    WholeLineL2SchurKernelData
      (weightedMovingHeatSlopeErrorKernel eta c t s)
      (weightedMovingHeatFullKernelSlopeErrorMass eta c t s) where
  mass_nonneg := weightedMovingHeatFullKernelSlopeErrorMass_nonneg eta c t s
  kernel_measurable := weightedMovingHeatSlopeErrorKernel_measurable ht hs
  absKernel_measurable := weightedMovingHeatSlopeErrorKernel_abs_measurable ht hs
  abs_row_integrable := weightedMovingHeatSlopeErrorKernel_abs_row_integrable ht hs
  abs_row_mass := weightedMovingHeatSlopeErrorKernel_abs_row_mass ht hs
  abs_col_integrable := weightedMovingHeatSlopeErrorKernel_abs_col_integrable ht hs
  abs_col_mass := weightedMovingHeatSlopeErrorKernel_abs_col_mass ht hs
  row_mul_l2_integrable :=
    weightedMovingHeatSlopeErrorKernel_row_mul_l2_integrable ht hs
end Chemotaxis.Paper1
end
end


