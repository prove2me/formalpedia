-- Prove2me | Definitions.hex_fa.hex_23.Def_EulerChunk3641_018a
-- name    : EulerChunk3641_018a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:18:12.047018+00:00
-- url     : https://prove2.me/theorems/fa2308c1-f7e4-5720-884a-3c01e25e4003
-- title:
--   EulerChunk3641_018a
-- statement:
--   EulerChunk3641_018a is a chunk of the Euler equation development, importing only the published server module Def_EulerChunk3641_017i. It continues the Euler sequence (POST-SEQUENCE row105, order idx121, pred 017i row104) with the pointwise decomposition of the corrected velocity and pressure packet. $$\mathrm{Euler}$$ The unit statements are preserved verbatim from the canonical chunk modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_017i (job 184d131d PUBLISHED run477, tid 1583acdf, server sha c625fb3d); all 120 canonical imports stripped; hog grep zero (_path/Field.congr absent per keeper); FULL expanded guard ZERO including comments, maxHeartbeats absent, universe-annotation zero; keeper prestage c6f1f3ae COMPLETE per report-018astaging.md (body verbatim from first section EulerChunkUnit, sole L1 Def_EulerChunk3641_017i SERVER); gate478 own olean-deleted rebuild EXIT0 Built 3.0s WALL 5s pinned v4.33.1 shared-cache Euler sandbox, FULL64 recomputed fresh == keeper metadata.

import Definitions.hex_15.hex_83.Def_EulerChunk3641_017i

section EulerChunkUnit

/-! Pointwise decomposition of the actual corrected velocity and pressure.
The identities concern the constructed exact packet, not an arbitrary
pair satisfying an energy bound. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set EulerAllOrderCorrectionData EulerLiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A)

theorem Budget.correctedFieldTower_eq :
    B.correctedFieldTower P = A.approximation.add (B.fieldTower P) := rfl

theorem Budget.correctedPressureTower_eq (R : ApproximationResidual P hT A) :
    B.correctedPressureTower P R = R.pressure.add (B.pressureTower P) := rfl

theorem Budget.correctedFieldTower_pointField (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (B.correctedFieldTower P).pointField t x =
      A.approximation.pointField t x + B.pointField P t x := by
  rw [B.correctedFieldTower_eq P, FieldTower.add_pointField,
    B.correctionTower_pointField P t]

theorem Budget.correctedPressureTower_pointField (R : ApproximationResidual P hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (B.correctedPressureTower P R).pointField t x =
      R.pressure.pointField t x + B.pointPressure P t x := by
  rw [B.correctedPressureTower_eq P R, FieldTower.add_pointField,
    B.pressureTower_pointField P t]

theorem exactPacketOfResidual_velocity_pointField (R : ApproximationResidual P hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (exactPacketOfResidual P B R).velocity.pointField t x =
      A.approximation.pointField t x + B.pointField P t x :=
  B.correctedFieldTower_pointField P t x

theorem exactPacketOfResidual_pressure_pointField (R : ApproximationResidual P hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (exactPacketOfResidual P B R).pressure.pointField t x =
      R.pressure.pointField t x + B.pointPressure P t x :=
  B.correctedPressureTower_pointField P R t x

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Radius reduction for actual finite weighted Sobolev norms. -/

noncomputable section

namespace EulerGevreyRadiusReduction

open Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
theorem weight_mono_radius {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (n : ℕ) :
    weight r n ≤ weight R n := by
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hR n) (sq_nonneg _)

theorem weightedNorm_mono_radius {s : ℕ} (q N : ℕ) {r R : ℝ}
    (hr : 0 ≤ r) (hR : r ≤ R) (u : SobolevSpace period s) :
    weightedNorm period q N r u ≤ weightedNorm period q N R u := by
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (weight_mono_radius hr hR n) (blockNorm_nonneg _)

omit [Fact (0 < period)] in
theorem weightedCoefficient_mono_radius {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (q N : ℕ) {r R : ℝ}
    (hr : 0 ≤ r) (hR : r ≤ R) :
    weightedCoefficient period K q N r ≤ weightedCoefficient period K q N R := by
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (weight_mono_radius hr hR n) (coefficientBlock_nonneg _)

theorem weightedNorm_mono_cutoff {s : ℕ} (q : ℕ) {N M : ℕ} (hNM : N ≤ M)
    (r : ℝ) (hr : 0 < r) (u : SobolevSpace period s) :
    weightedNorm period q N r u ≤ weightedNorm period q M r u := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun n _ _ => mul_nonneg (weight_pos hr n).le (blockNorm_nonneg _))

omit [Fact (0 < period)] in
theorem weightedCoefficient_mono_cutoff {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (q : ℕ) {N M : ℕ} (hNM : N ≤ M)
    (r : ℝ) (hr : 0 < r) :
    weightedCoefficient period K q N r ≤ weightedCoefficient period K q M r := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun n _ _ => mul_nonneg (weight_pos hr n).le (coefficientBlock_nonneg _))

/-- A retained weighted norm depends only on the genuine underlying field. -/
theorem weightedNorm_unique {s t : ℕ} (q N : ℕ) (r : ℝ)
    (u : SobolevSpace period s) (v : SobolevSpace period t)
    (huv : value period u = value period v) (hs : N+q ≤ s) (ht : N+q ≤ t) :
    weightedNorm period q N r u = weightedNorm period q N r v := by
  apply sum_congr rfl
  intro n hn
  congr 1
  exact blockNorm_unique period (toJet period u) (toJet period v) huv
    (by have := mem_range.mp hn; omega) (by have := mem_range.mp hn; omega)

/-- The four actual coordinate derivatives form exactly the next external block. -/
theorem derivative_block_sum {s : ℕ} (q n : ℕ) (hn : n+q ≤ s)
    (u : SobolevSpace period (s+1)) :
    (∑ i : Fin 4, blockNorm period (toJet period (derivativeOperator period s i u)) q n) =
      blockNorm period (toJet period u) q (n+1) := by
  let J : SpatialJet period standardDirection (s+1) (value period u) :=
    .succ (fun i => value period (derivativeOperator period s i u))
      (fun i => toJet period (derivativeOperator period s i u))
      (fun i => derivativeOperator_hasDerivAt period i u)
  rw [blockNorm_unique period (toJet period u) J rfl (by omega) (by omega), blockNorm_succ]
  rfl

omit [Fact (0 < period)] in
/-- A fixed exponential absorbs the square introduced by one factorial shift. -/
theorem successor_square_le_four_two_pow (n : ℕ) :
    ((n+1 : ℕ) : ℝ)^2 ≤ 4*(2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n; norm_num
    by_cases h1 : n = 1
    · subst n; norm_num
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hs : ((n+1+1 : ℕ) : ℝ)^2 ≤ 2*((n+1 : ℕ) : ℝ)^2 := by
      push_cast
      nlinarith [sq_nonneg ((n : ℝ)-2)]
    calc
      _ ≤ 2*((n+1 : ℕ) : ℝ)^2 := hs
      _ ≤ 2*(4*(2 : ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

omit [Fact (0 < period)] in
theorem weight_half_le_shift (R : ℝ) (hR : 0 < R) (n : ℕ) :
    weight (R/2) n ≤ (4/R)*weight R (n+1) := by
  have hn := successor_square_le_four_two_pow n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hp : (0 : ℝ) < (2 : ℝ)^n := by positivity
  unfold weight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ R, div_pow]
  have he : (4/R)*(R^n*R/(((n+1 : ℕ) : ℝ)*(n.factorial : ℝ))^2) =
      4*R^n/(((n+1 : ℕ) : ℝ)^2*(n.factorial : ℝ)^2) := by
    field_simp
  rw [he, div_div]
  apply (div_le_div_iff₀ (mul_pos hp (sq_pos_of_pos hf)) (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left hn (mul_nonneg (pow_nonneg hR.le n) (sq_nonneg (n.factorial : ℝ)))
  nlinarith only [hm]

/-- Halving the positive radius pays for one full spatial/angular derivative,
with no dependence on the external cutoff. -/
theorem weightedNorm_derivative_half {s : ℕ} (q N : ℕ) (hN : N+q ≤ s)
    (R : ℝ) (hR : 0 < R) (u : SobolevSpace period (s+1)) :
    (∑ i : Fin 4, weightedNorm period q N (R/2) (derivativeOperator period s i u)) ≤
      (4/R)*weightedNorm period q (N+1) R u := by
  calc
    _ = ∑ n ∈ range (N+1), weight (R/2) n * blockNorm period (toJet period u) q (n+1) := by
      unfold weightedNorm
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [← mul_sum, derivative_block_sum period q n (by have := mem_range.mp hn; omega)]
    _ ≤ ∑ n ∈ range (N+1), (4/R)*weight R (n+1)*blockNorm period (toJet period u) q (n+1) := by
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
        (weight_half_le_shift R hR n) (blockNorm_nonneg _)
    _ = (4/R)*(∑ n ∈ range (N+1), weight R (n+1)*blockNorm period (toJet period u) q (n+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold weightedNorm
      conv_rhs => rw [sum_range_succ']
      exact le_add_of_nonneg_right
        (mul_nonneg (weight_pos hR 0).le (blockNorm_nonneg (q := q) (n := 0) (toJet period u)))

end EulerGevreyRadiusReduction
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual weighted correction and derivative bounds at a fixed positive radius. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open Set Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerAllOrderCorrectionData EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerGevreyMetricEstimate EulerGevreyRadiusReduction EulerSobolevGevreyOperators

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The fixed radius retained for the correction, its pressure, and its time derivative. -/
def Budget.reducedRadius (B : Budget period hT A) : ℝ := B.initialRadius/4

/-- The actual target-error envelope converted from metric energy to the fixed H⁶ word norm. -/
def Budget.correctionSize (B : Budget period hT A) : ℝ :=
  metricAmplification B.metric.c*(B.delta/2)

theorem Budget.growth_pos (B : Budget period hT A) : 0 < B.growthCoefficient :=
  (combinedConstant_pos period (B.spatial 6 le_rfl).full
    (A.metricBudget period hT.le B.metric 7)).trans_le (B.growth_bound 6 le_rfl)

theorem Budget.radius_bounds (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    B.initialRadius/2 ≤ B.radius t ∧ B.radius t ≤ B.initialRadius := by
  have hG := (B.growth_pos period).le
  have hd := (B.spatial 6 le_rfl).drift_nonneg
  have hδ := B.delta_pos.le
  have hs : 0 ≤ 2*B.growthCoefficient*((B.spatial 6 le_rfl).drift+B.delta) := by positivity
  have ht := mul_le_mul_of_nonneg_left t.property.2 hs
  have hzero := mul_nonneg hs t.property.1
  rw [B.radius_eq 6 le_rfl t]
  constructor <;> linarith [B.decay 6 le_rfl]

theorem Budget.reducedRadius_pos (B : Budget period hT A) : 0 < B.reducedRadius period := by
  exact div_pos B.radius_pos (by norm_num)

theorem Budget.reducedRadius_le_half (B : Budget period hT A) (t : Icc (0 : ℝ) T) :
    B.reducedRadius period ≤ B.radius t/2 := by
  have h := (B.radius_bounds period t).1
  dsimp [Budget.reducedRadius]
  linarith

theorem Budget.correctionSize_nonneg (B : Budget period hT A) : 0 ≤ B.correctionSize period := by
  have hμ := metricAmplification_one_le B.metric.c_pos
  have hδ := B.delta_pos.le
  dsimp [Budget.correctionSize]
  positivity

/-- The actual common correction retains the quantitative residual energy
of any finite realization containing the requested words. -/
theorem Budget.fieldTower_weightedNorm_residual (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hN : N ≤ q-4) (hNq : N+6 ≤ q+1)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.radius t) ((B.fieldTower period).realization s t) ≤
      metricAmplification B.metric.c *
        (2*(B.spatial q hq).full.residual*Real.exp (3*B.growthCoefficient*t.val)) := by
  have hv : value period ((B.fieldTower period).realization s t) =
      value period (B.solution period q hq t) := by
    rw [(B.fieldTower period).value_eq]
    exact (B.solution_value_common period q hq t).symm
  rw [weightedNorm_unique period 6 N (B.radius t) _ _ hv hs hNq]
  have h := weightedNorm_le_energy period N hNq (B.radius t)
    ((B.spatial q hq).full.radius_pos t) (B.metric.operatorPath period t)
    (B.solution period q hq t) B.metric.c B.metric.c_pos (B.metric.operator_coercive period t)
  exact h.trans (mul_le_mul_of_nonneg_left (B.solution_energy period q hq N hN hNq t).1
    (zero_le_one.trans (metricAmplification_one_le B.metric.c_pos)))

/-- At every finite cutoff, the norm bounds the one constructed common field. -/
theorem Budget.fieldTower_weightedNorm_delta (B : Budget period hT A)
    (s N : ℕ) (hN : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.radius t) ((B.fieldTower period).realization s t) ≤
      B.correctionSize period := by
  have hv : value period ((B.fieldTower period).realization s t) =
      value period (B.solution period (N+6) (by omega) t) := by
    rw [(B.fieldTower period).value_eq]
    exact (B.solution_value_common period (N+6) (by omega) t).symm
  rw [weightedNorm_unique period 6 N (B.radius t) _ _ hv hN (by omega)]
  have h := weightedNorm_le_energy period N (by omega : N+6 ≤ (N+6)+1) (B.radius t)
    ((B.spatial (N+6) (by omega)).full.radius_pos t) (B.metric.operatorPath period t)
    (B.solution period (N+6) (by omega) t) B.metric.c B.metric.c_pos
    (B.metric.operator_coercive period t)
  exact h.trans (mul_le_mul_of_nonneg_left
    (B.solution_energy period (N+6) (by omega) N (by omega) (by omega) t).2
    (zero_le_one.trans (metricAmplification_one_le B.metric.c_pos)))

/-- The correction estimate holds at the same fixed quarter of the initial
radius for the whole time interval. -/
theorem Budget.fieldTower_reducedNorm (B : Budget period hT A)
    (s N : ℕ) (hN : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period)
      ((B.fieldTower period).realization s t) ≤ B.correctionSize period := by
  have hr : B.reducedRadius period ≤ B.radius t := by
    have hh := B.reducedRadius_le_half period t
    have hp := (B.spatial 6 le_rfl).full.radius_pos t
    linarith
  exact (weightedNorm_mono_radius period 6 N (B.reducedRadius_pos period).le hr _).trans
    (B.fieldTower_weightedNorm_delta period s N hN t)

/-- One extra derivative costs only the fixed reciprocal initial radius.
The estimate is simultaneous in all four genuine coordinate derivatives. -/
theorem Budget.fieldTower_reducedDerivativeNorm (B : Budget period hT A)
    (s N : ℕ) (hN : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    (∑ i : Fin 4, weightedNorm period 6 N (B.reducedRadius period)
      (derivativeOperator period s i ((B.fieldTower period).realization (s+1) t))) ≤
      (8/B.initialRadius)*B.correctionSize period := by
  have hR := (B.spatial 6 le_rfl).full.radius_pos t
  have hfrac : 4/B.radius t ≤ 8/B.initialRadius := by
    apply (div_le_div_iff₀ hR B.radius_pos).mpr
    linarith [(B.radius_bounds period t).1]
  calc
    _ ≤ ∑ i : Fin 4, weightedNorm period 6 N (B.radius t/2)
        (derivativeOperator period s i ((B.fieldTower period).realization (s+1) t)) := by
      exact sum_le_sum fun i _ => weightedNorm_mono_radius period 6 N
        (B.reducedRadius_pos period).le (B.reducedRadius_le_half period t) _
    _ ≤ (4/B.radius t)*weightedNorm period 6 (N+1) (B.radius t)
        ((B.fieldTower period).realization (s+1) t) :=
      weightedNorm_derivative_half period 6 N hN (B.radius t) hR _
    _ ≤ (4/B.radius t)*B.correctionSize period :=
      mul_le_mul_of_nonneg_left (B.fieldTower_weightedNorm_delta period (s+1) (N+1) (by omega) t)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (B.correctionSize_nonneg period)

/-- The scalar residual budget itself is small; this follows from the
actual bootstrap input and does not assume a pressure estimate. -/
theorem Budget.residual_le_delta (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) :
    (B.spatial q hq).full.residual ≤ B.delta/4 := by
  have he : 1 ≤ Real.exp (3*B.growthCoefficient*T) :=
    Real.one_le_exp_iff.mpr (by have hG := (B.growth_pos period).le; positivity)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*(B.spatial q hq).full.residual by have := (B.spatial q hq).full.residual_pos; positivity)
  have hs := B.small q hq
  linarith

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual raw-source, elliptic-pressure, and time-source bounds at a smaller radius. -/

noncomputable section

namespace EulerGevreyCorrectionSourceBounds

open Set Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevGevreyOperators
  EulerGevreyRadiusReduction EulerGevreyRestriction EulerH6Nonlinear EulerSobolevTransport
  EulerGevreyOrderZero EulerGevreyNonlinearEstimate EulerGevreyUniformConstants
  EulerCorrectionEnergyData EulerSobolevCoefficientPressure EulerInviscidSobolevEvolution

variable (period : ℝ) [Fact (0 < period)]

/-- The explicit polynomial controlling the literal unprojected correction source. -/
def sourceBound (B0 B1 A0 A2 residual E DE : ℝ) : ℝ :=
  productConstant period 3*(B0+E)*DE + residual +
    (productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)*E +
    A2*productConstant period 3*E^2

theorem sourceBound_nonneg {B0 B1 A0 A2 residual E DE : ℝ}
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2)
    (hr : 0 ≤ residual) (hE : 0 ≤ E) (hDE : 0 ≤ DE) :
    0 ≤ sourceBound period B0 B1 A0 A2 residual E DE := by
  have hP := productConstant_nonneg period 3
  unfold sourceBound
  positivity

/-- The actual transport estimate uses the sum of genuine derivative
norms, rather than a derivative bound on a hypothetical solution. -/
theorem weightedNorm_transport {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (r : ℝ) (hr : 0 < r) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    weightedNorm period 6 N r (transportBilinear period hs L hL u v) ≤
      productConstant period 3*weightedNorm period 6 N r u*
        ∑ i : Fin 4, weightedNorm period 6 N r (derivativeOperator period s i v) := by
  rw [transportBilinear_apply]
  apply (weightedNorm_sum_le period 6 N hN r hr univ _).trans
  calc
    _ ≤ ∑ i : Fin 4, productConstant period 3*
        weightedNorm period 6 N r (truncateOperator period s u)*
        weightedNorm period 6 N r (derivativeOperator period s i v) :=
      sum_le_sum fun i _ => weightedNorm_product period hs N hN r hr (L i) (hL i) _ _
    _ = _ := by rw [weightedNorm_truncate period 6 N hN, ← mul_sum]

variable {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
  {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)}
  {P : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}

/-- All inputs on the right are the actual prescribed coefficient and
background budgets, and norms of the given error and its derivatives. -/
theorem rawSource_smallerRadius_bound (S : SpatialBudget period hq D P R)
    (N : ℕ) (hNP : N ≤ P) (hN : N+6 ≤ q+1) (t : Icc (0 : ℝ) T)
    (r : ℝ) (hr : 0 < r) (hrR : r ≤ R t) (E DE : ℝ)
    (e : SobolevSpace period ((q+1)+1))
    (he : weightedNorm period 6 N r e ≤ E)
    (hde : (∑ i : Fin 4, weightedNorm period 6 N r (derivativeOperator period (q+1) i e)) ≤ DE) :
    weightedNorm period 6 N r (D.rawSource period hq t e) ≤
      sourceBound period S.B0 S.B1 S.A0 S.A2 S.residual E DE := by
  have hP0 := productConstant_nonneg period 3
  have hE0 := (weightedNorm_nonneg period 6 N r hr e).trans he
  have hDE0 := (sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin 4))) =>
    weightedNorm_nonneg period 6 N r hr (derivativeOperator period (q+1) i e))).trans hde
  have hz : weightedNorm period 6 N r (D.approximation t) ≤ S.B0 :=
    ((weightedNorm_mono_radius period 6 N hr.le hrR _).trans
      (weightedNorm_mono_cutoff period 6 hNP (R t) (S.radius_pos t) _)).trans (S.background t)
  have hdz : (∑ i : Fin 4, weightedNorm period 6 N r
      (derivativeOperator period (q+1) i (D.approximation t))) ≤ S.B1 := by
    apply le_trans _ (S.background_derivative t)
    exact sum_le_sum fun i _ => (weightedNorm_mono_radius period 6 N hr.le hrR _).trans
      (weightedNorm_mono_cutoff period 6 hNP (R t) (S.radius_pos t) _)
  have hl : weightedCoefficient period (D.linear.jet t) 6 N r ≤ S.A0 :=
    ((weightedCoefficient_mono_radius period _ 6 N hr.le hrR).trans
      (weightedCoefficient_mono_cutoff period _ 6 hNP (R t) (S.radius_pos t))).trans (S.linear t)
  have hc : (∑ i : Fin 3, weightedCoefficient period ((D.quadratic i).jet t) 6 N r) ≤ S.A2 := by
    apply le_trans _ (S.quadratic t)
    exact sum_le_sum fun i _ => (weightedCoefficient_mono_radius period _ 6 N hr.le hrR).trans
      (weightedCoefficient_mono_cutoff period _ 6 hNP (R t) (S.radius_pos t))
  have hf : weightedNorm period 6 N r (D.residual t) ≤ S.residual :=
    ((weightedNorm_mono_radius period 6 N hr.le hrR _).trans
      (weightedNorm_mono_cutoff period 6 hNP (R t) (S.radius_pos t) _)).trans (S.residual_bound t)
  let L := velocityComponents D.κ D.direction
  have hL : ∀ i, ‖L i‖ ≤ 1 := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  have hzE : weightedNorm period 6 N r (D.approximation t+e) ≤ S.B0+E :=
    (weightedNorm_add_le period 6 N (by omega) r hr _ _).trans (add_le_add hz he)
  have htransport := weightedNorm_transport period hq N hN r hr L hL (D.approximation t+e) e
  have htransport' : weightedNorm period 6 N r
      (transportBilinear period hq L hL (D.approximation t+e) e) ≤
      productConstant period 3*(S.B0+E)*DE := by
    apply htransport.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hzE hP0) hde
      (sum_nonneg fun i _ => weightedNorm_nonneg period 6 N r hr _)
      (mul_nonneg hP0 (add_nonneg S.B0_nonneg hE0))
  have ho := orderZeroSource_uniform period hq N hN r hr L hL
    (D.linear.coefficient t) (D.linear.jet t) (fun i => (D.quadratic i).coefficient t)
    (fun i => (D.quadratic i).jet t) (D.approximation t) e (D.residual t)
    S.B0 S.B1 S.A0 S.A2 S.residual S.A2_nonneg hz hdz hl hc hf
  have hlin : 0 ≤ productConstant period 3*S.B1+S.A0+2*S.A2*productConstant period 3*S.B0 := by
    have := S.B1_nonneg; have := S.A0_nonneg; have := S.A2_nonneg; have := S.B0_nonneg
    positivity
  have ho' := ho.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hlin))
    (mul_le_mul_of_nonneg_left (sq_le_sq₀ (weightedNorm_nonneg period 6 N r hr e) hE0 |>.mpr he)
      (mul_nonneg S.A2_nonneg hP0)))
  rw [correctionData_rawSource_split]
  exact (weightedNorm_add_le period 6 N hN r hr _ _).trans
    ((add_le_add htransport' ho').trans_eq (by unfold sourceBound; ring))

/-- The actual elliptic inverse acts at the smaller radius using the same
proved coefficient budget. -/
theorem pressure_smallerRadius_bound (S : SpatialBudget period hq D P R)
    (N : ℕ) (hNP : N ≤ P) (hN : N+6 ≤ q+1) (t : Icc (0 : ℝ) T)
    (r : ℝ) (hr : 0 < r) (hrR : r ≤ R t) (E DE : ℝ)
    (e : SobolevSpace period ((q+1)+1))
    (he : weightedNorm period 6 N r e ≤ E)
    (hde : (∑ i : Fin 4, weightedNorm period 6 N r (derivativeOperator period (q+1) i e)) ≤ DE) :
    weightedNorm period 6 N r (D.pressure period hq t e) ≤
      2*S.M*sourceBound period S.B0 S.B1 S.A0 S.A2 S.residual E DE := by
  have hM : 0 ≤ S.M := zero_le_one.trans S.M_one_le
  have hsmall : 4*S.M*(r*S.Rc) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrR S.Rc_nonneg) (by positivity)).trans
      (S.radius_small t)
  rw [CorrectionData.pressure, weightedNorm_neg period 6 N hN]
  exact (weightedNorm_pressure period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos
    (D.metric_pos t) N hN r S.Rc S.M hr S.Rc_nonneg S.M_one_le (S.inverse_six t) hsmall
    (fun l hl hlN => S.metric_derivatives t l hl (hlN.trans hNP)) _).trans
      (mul_le_mul_of_nonneg_left
        (rawSource_smallerRadius_bound period S N hNP hN t r hr hrR E DE e he hde) (by positivity))

/-- The metric multiplication cost remains independent of the cutoff. -/
theorem metric_smallerRadius_bound (S : SpatialBudget period hq D P R)
    (N : ℕ) (hNP : N ≤ P) (t : Icc (0 : ℝ) T)
    (r : ℝ) (hr : 0 < r) (hrR : r ≤ R t) :
    weightedCoefficient period (D.metric.jet t) 6 N r ≤ 448*S.B+1 := by
  have hM : 0 ≤ S.M := zero_le_one.trans S.M_one_le
  have hx : 0 ≤ r*S.Rc := mul_nonneg hr.le S.Rc_nonneg
  have hsmall : 4*S.M*(r*S.Rc) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrR S.Rc_nonneg) (by positivity)).trans
      (S.radius_small t)
  have hhalf : r*S.Rc ≤ 1/2 := by nlinarith [S.M_one_le]
  exact weightedCoefficient_uniform period (D.metric.jet t) N r S.Rc S.B hr S.Rc_nonneg hhalf
    (S.metric_base t) (fun l hl hlN => S.metric_derivatives t l hl (hlN.trans hNP))

/-- The actual projected time source is bounded by the raw source and its
constructed signed pressure, with no time-derivative hypothesis. -/
theorem timeSource_smallerRadius_bound (S : SpatialBudget period hq D P R)
    (N : ℕ) (hNP : N ≤ P) (hN : N+6 ≤ q+1) (t : Icc (0 : ℝ) T)
    (r : ℝ) (hr : 0 < r) (hrR : r ≤ R t) (E DE : ℝ)
    (e : SobolevSpace period ((q+1)+1))
    (he : weightedNorm period 6 N r e ≤ E)
    (hde : (∑ i : Fin 4, weightedNorm period 6 N r (derivativeOperator period (q+1) i e)) ≤ DE) :
    weightedNorm period 6 N r ((D.coefficients period hq).apply t e) ≤
      (1+2*S.M*(448*S.B+1))*sourceBound period S.B0 S.B1 S.A0 S.A2 S.residual E DE := by
  have hraw := rawSource_smallerRadius_bound period S N hNP hN t r hr hrR E DE e he hde
  have hp := pressure_smallerRadius_bound period S N hNP hN t r hr hrR E DE e he hde
  have hmetric := metric_smallerRadius_bound period S N hNP t r hr hrR
  have hB0 := S.B_nonneg
  rw [CorrectionData.source_sobolev, sub_eq_add_neg]
  apply (weightedNorm_add_le period 6 N hN r hr _ _).trans
  rw [weightedNorm_neg period 6 N hN, weightedNorm_neg period 6 N hN]
  have hm := (weightedNorm_coefficient period (D.metric.jet t) 6 N hN r hr
    (D.pressure period hq t e)).trans
      (mul_le_mul hmetric hp (weightedNorm_nonneg period 6 N r hr _) (by positivity))
  exact (add_le_add hraw hm).trans_eq (by ring)

end EulerGevreyCorrectionSourceBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-! Smaller-radius quantitative bounds for the constructed common pressure
and the actual first time derivative of the correction. -/

noncomputable section

namespace EulerGevreyCorrectionSourceBounds

open EulerH6Nonlinear

variable (period : ℝ) [Fact (0 < period)]

/-- Scaling a small error and its first derivatives leaves a linear
smallness factor in the actual quadratic source bound. -/
theorem sourceBound_scaling {B0 B1 A0 A2 residual E DE δ : ℝ}
    (hA2 : 0 ≤ A2) (hE : 0 ≤ E) (hDE : 0 ≤ DE)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hr : residual ≤ δ) :
    sourceBound period B0 B1 A0 A2 residual (δ*E) (δ*DE) ≤
      sourceBound period B0 B1 A0 A2 1 E DE*δ := by
  have hP := productConstant_nonneg period 3
  have hquad : 0 ≤ productConstant period 3*E*DE + A2*productConstant period 3*E^2 := by positivity
  have hsq : δ^2 ≤ δ := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hsq hquad
  unfold sourceBound
  nlinarith only [hr, hm]

end EulerGevreyCorrectionSourceBounds

namespace EulerAllOrderDriftCorrection

open Set Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData
  EulerCorrectionOperators EulerGevreyMetricEstimate EulerSobolevGevreyOperators
  EulerGevreyRadiusReduction EulerGevreyCorrectionSourceBounds

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The explicit raw-source bound before using the target-error smallness. -/
def Budget.sourceSize (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) : ℝ :=
  let S := (B.spatial q hq).full
  sourceBound period S.B0 S.B1 S.A0 S.A2 S.residual
    (B.correctionSize period) ((8/B.initialRadius)*B.correctionSize period)

/-- The factor in the correction bound after removing the common delta. -/
def Budget.baseCorrectionSize (B : Budget period hT A) : ℝ := metricAmplification B.metric.c/2

/-- An explicit source constant involving only the prescribed norm budgets
and the reciprocal initial radius; it is independent of delta. -/
def Budget.sourceCost (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) : ℝ :=
  let S := (B.spatial q hq).full
  sourceBound period S.B0 S.B1 S.A0 S.A2 1
    (B.baseCorrectionSize period) ((8/B.initialRadius)*B.baseCorrectionSize period)

def Budget.pressureCost (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) : ℝ :=
  2*(B.spatial q hq).full.M*B.sourceCost period q hq

def Budget.timeDerivativeCost (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) : ℝ :=
  (1+2*(B.spatial q hq).full.M*(448*(B.spatial q hq).full.B+1))*B.sourceCost period q hq

theorem Budget.baseCorrectionSize_nonneg (B : Budget period hT A) :
    0 ≤ B.baseCorrectionSize period := by
  exact div_nonneg (zero_le_one.trans (metricAmplification_one_le B.metric.c_pos)) (by norm_num)

theorem Budget.sourceSize_le_delta (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) :
    B.sourceSize period q hq ≤ B.sourceCost period q hq*B.delta := by
  have hr : (B.spatial q hq).full.residual ≤ B.delta :=
    (B.residual_le_delta period q hq).trans (by have := B.delta_pos; linarith)
  have hE := B.baseCorrectionSize_nonneg period
  have hDE : 0 ≤ (8/B.initialRadius)*B.baseCorrectionSize period :=
    mul_nonneg (div_nonneg (by norm_num) B.radius_pos.le) hE
  have h := sourceBound_scaling period (B0 := (B.spatial q hq).full.B0)
    (B1 := (B.spatial q hq).full.B1) (A0 := (B.spatial q hq).full.A0)
    (B.spatial q hq).full.A2_nonneg hE hDE
    B.delta_pos.le B.delta_le_one hr
  convert h using 1
  · dsimp [Budget.sourceSize, Budget.correctionSize, Budget.baseCorrectionSize]
    congr 1 <;> ring
  · rfl

theorem Budget.sourceCost_nonneg (B : Budget period hT A) (q : ℕ) (hq : 6 ≤ q) :
    0 ≤ B.sourceCost period q hq := by
  exact sourceBound_nonneg period (B.spatial q hq).full.B0_nonneg (B.spatial q hq).full.B1_nonneg
    (B.spatial q hq).full.A0_nonneg (B.spatial q hq).full.A2_nonneg (by norm_num)
    (B.baseCorrectionSize_nonneg period)
    (mul_nonneg (div_nonneg (by norm_num) B.radius_pos.le) (B.baseCorrectionSize_nonneg period))

private theorem tower_weightedNorm_eq (F : FieldTower period T) (s u N : ℕ)
    (hs : N+6 ≤ s) (hu : N+6 ≤ u) (r : ℝ) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N r (F.realization s t) =
      weightedNorm period 6 N r (F.realization u t) := by
  apply weightedNorm_unique period 6 N r _ _ _ hs hu
  rw [F.value_eq, F.value_eq]

/-- The common raw source is bounded at the fixed smaller radius, using
only the actual correction and derivative bounds already proved. -/
theorem Budget.rawSourceTower_reducedNorm (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hNq : N+4 ≤ q)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period) ((B.rawSourceTower period).realization s t) ≤
      B.sourceSize period q hq := by
  have hrR : B.reducedRadius period ≤ B.radius t := by
    have h := B.reducedRadius_le_half period t
    have hp := (B.spatial q hq).full.radius_pos t
    linarith
  have h := rawSource_smallerRadius_bound period (B.spatial q hq).full N (by omega) (by omega)
    t (B.reducedRadius period) (B.reducedRadius_pos period) hrR
    (B.correctionSize period) ((8/B.initialRadius)*B.correctionSize period)
    ((B.fieldTower period).realization (q+3) t)
    (B.fieldTower_reducedNorm period (q+3) N (by omega) t)
    (B.fieldTower_reducedDerivativeNorm period (q+2) N (by omega) t)
  change weightedNorm period 6 N (B.reducedRadius period)
    ((A.atOrder period (q+2)).rawSource period (by omega) t
      ((B.fieldTower period).realization (q+3) t)) ≤ B.sourceSize period q hq at h
  rw [B.rawSource_eq_realization period (q+2) (by omega)] at h
  rw [tower_weightedNorm_eq period (B.rawSourceTower period) s (q+2) N hs (by omega)]
  exact h

/-- The pressure is the actual common signed pressure obtained from the
coercive elliptic inverse, with an explicit smaller-radius bound. -/
theorem Budget.pressureTower_reducedNorm (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hNq : N+4 ≤ q)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period) ((B.pressureTower period).realization s t) ≤
      2*(B.spatial q hq).full.M*B.sourceSize period q hq := by
  have hrR : B.reducedRadius period ≤ B.radius t := by
    have h := B.reducedRadius_le_half period t
    have hp := (B.spatial q hq).full.radius_pos t
    linarith
  have h := pressure_smallerRadius_bound period (B.spatial q hq).full N (by omega) (by omega)
    t (B.reducedRadius period) (B.reducedRadius_pos period) hrR
    (B.correctionSize period) ((8/B.initialRadius)*B.correctionSize period)
    ((B.fieldTower period).realization (q+3) t)
    (B.fieldTower_reducedNorm period (q+3) N (by omega) t)
    (B.fieldTower_reducedDerivativeNorm period (q+2) N (by omega) t)
  change weightedNorm period 6 N (B.reducedRadius period)
    ((A.atOrder period (q+2)).pressure period (by omega) t
      ((B.fieldTower period).realization (q+3) t)) ≤
        2*(B.spatial q hq).full.M*B.sourceSize period q hq at h
  rw [← B.solution_eq_realization period (q+2) (by omega), B.pressure_eq_realization] at h
  rw [tower_weightedNorm_eq period (B.pressureTower period) s (q+2) N hs (by omega)]
  exact h

/-- The actual continuous time-derivative field has the bound obtained
from its literal raw-source and signed-pressure equation. -/
theorem Budget.timeDerivativeTower_reducedNorm (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hNq : N+4 ≤ q)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period) ((B.timeDerivativeTower period).realization s t) ≤
      (1+2*(B.spatial q hq).full.M*(448*(B.spatial q hq).full.B+1))*B.sourceSize period q hq := by
  have hrR : B.reducedRadius period ≤ B.radius t := by
    have h := B.reducedRadius_le_half period t
    have hp := (B.spatial q hq).full.radius_pos t
    linarith
  have h := timeSource_smallerRadius_bound period (B.spatial q hq).full N (by omega) (by omega)
    t (B.reducedRadius period) (B.reducedRadius_pos period) hrR
    (B.correctionSize period) ((8/B.initialRadius)*B.correctionSize period)
    ((B.fieldTower period).realization (q+3) t)
    (B.fieldTower_reducedNorm period (q+3) N (by omega) t)
    (B.fieldTower_reducedDerivativeNorm period (q+2) N (by omega) t)
  change weightedNorm period 6 N (B.reducedRadius period)
    (((A.atOrder period (q+2)).coefficients period (by omega)).apply t
      ((B.fieldTower period).realization (q+3) t)) ≤
        (1+2*(B.spatial q hq).full.M*(448*(B.spatial q hq).full.B+1))*B.sourceSize period q hq at h
  rw [B.source_eq_timeDerivativeTower period (q+2) (by omega)] at h
  rw [tower_weightedNorm_eq period (B.timeDerivativeTower period) s (q+2) N hs (by omega)]
  exact h

/-- The actual pressure-gradient norm is linear in the target error. -/
theorem Budget.pressureTower_reducedNorm_delta (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hNq : N+4 ≤ q)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period) ((B.pressureTower period).realization s t) ≤
      B.pressureCost period q hq*B.delta := by
  have hM := zero_le_one.trans (B.spatial q hq).full.M_one_le
  exact (B.pressureTower_reducedNorm period q hq N hNq s hs t).trans
    ((mul_le_mul_of_nonneg_left (B.sourceSize_le_delta period q hq) (by positivity)).trans_eq
      (by unfold Budget.pressureCost; ring))

/-- The actual first time derivative has the same linear target-error
factor, at the same fixed radius and every finite external cutoff. -/
theorem Budget.timeDerivativeTower_reducedNorm_delta (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (N : ℕ) (hNq : N+4 ≤ q)
    (s : ℕ) (hs : N+6 ≤ s) (t : Icc (0 : ℝ) T) :
    weightedNorm period 6 N (B.reducedRadius period) ((B.timeDerivativeTower period).realization s t) ≤
      B.timeDerivativeCost period q hq*B.delta := by
  have hM := zero_le_one.trans (B.spatial q hq).full.M_one_le
  have hB := (B.spatial q hq).full.B_nonneg
  exact (B.timeDerivativeTower_reducedNorm period q hq N hNq s hs t).trans
    ((mul_le_mul_of_nonneg_left (B.sourceSize_le_delta period q hq) (by positivity)).trans_eq
      (by unfold Budget.timeDerivativeCost; ring))

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual pointwise mixed derivatives from the finite weighted Sobolev
norms of one coherent field tower. No pointwise estimate is assumed. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerSobolevPointEvaluation
  EulerSobolevWordLevel EulerH6Pressure EulerStrongSmoothJet EulerMetricTransport
  EulerSobolevGevreyOperators EulerPacketWeights
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : EulerAllOrderCorrectionData.FieldTower P T)

/-- The canonical representative has exactly the mixed derivative
represented by the genuine Sobolev word at any retained high order. -/
theorem pointField_wordAtLevel (s q n : ℕ) (hq : 3 ≤ q) (hn : n+q ≤ s)
    (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    iteratedFieldDerivative P w (A.pointField t) x =
      pointEvaluation P x (restrictOperator P hq
        (wordAtLevel P q n w hn (A.realization s t))) := by
  symm
  apply pointEvaluation_eq
  · exact smoothField_continuous P _ (iteratedFieldDerivative_smooth P w _ (A.pointField_smooth t))
  · have ha : (value P (A.realization s t) : LiftDomain P → Vector3) =ᵐ[liftMeasure P]
        A.pointField t := by rw [A.value_eq]; exact A.pointField_ae t
    exact wordAtLevel_ae P q n w hn (A.realization s t) (A.pointField t) ha (A.pointField_smooth t)

/-- The sum of all mixed pointwise words is bounded by the actual
external Sobolev block, with a fixed base-order evaluation constant. -/
theorem pointField_wordSum_le_block (s q n : ℕ) (hq : 3 ≤ q) (hn : n+q ≤ s)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*blockNorm P (toJet P (A.realization s t)) q n := by
  have hS := sobolevEmbeddingConstant_nonneg P 3
  have hw (w : Fin n → Fin 4) :
      ‖iteratedFieldDerivative P w (A.pointField t) x‖ ≤
        sobolevEmbeddingConstant P 3*sobolevSize P (directions := standardDirection) q
          ((toJet P (A.realization s t)).word w) := by
    rw [A.pointField_wordAtLevel s q n hq hn w t x]
    have hb := representative_bound P
      (restrictOperator P hq (wordAtLevel P q n w hn (A.realization s t))) x
    have hr := restrictOperator_bound P hq (wordAtLevel P q n w hn (A.realization s t))
    have hu := norm_le_sumNorm P (wordAtLevel P q n w hn (A.realization s t))
    have he : sumNorm P (wordAtLevel P q n w hn (A.realization s t)) =
        sobolevSize P (directions := standardDirection) q ((toJet P (A.realization s t)).word w) := by
      rw [sumNorm_wordAtLevel, sobolevSize_eq P
        (EulerH6Pressure.SpatialJet.derivativeJet (toJet P (A.realization s t)) w hn)]
    exact hb.trans (mul_le_mul_of_nonneg_left ((hr.trans hu).trans_eq he) hS)
  calc
    _ ≤ ∑ w : Fin n → Fin 4, sobolevEmbeddingConstant P 3*
        sobolevSize P (directions := standardDirection) q ((toJet P (A.realization s t)).word w) :=
      sum_le_sum fun w _ => hw w
    _ = _ := by rw [← mul_sum, blockNorm_eq_word_sizes (toJet P (A.realization s t)) hn]

/-- Selecting the actual nth summand of a weighted Sobolev norm gives
the full pointwise mixed-word bound, without an alphabet factor. -/
theorem pointField_wordSum_weighted (s q N n : ℕ) (hq : 3 ≤ q)
    (hns : n+q ≤ s) (hnN : n ≤ N) (ρ : ℝ) (hρ : 0 < ρ)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    weight ρ n*(∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*weightedNorm P q N ρ (A.realization s t) := by
  have hs := single_le_sum (s := range (N+1))
    (fun j _ => mul_nonneg (weight_pos hρ j).le
      (blockNorm_nonneg (q := q) (n := j) (toJet P (A.realization s t))))
    (show n ∈ range (N+1) by simp; omega)
  have hw := mul_le_mul_of_nonneg_left (A.pointField_wordSum_le_block s q n hq hns t x)
    (weight_pos hρ n).le
  calc
    _ ≤ weight ρ n*(sobolevEmbeddingConstant P 3*blockNorm P (toJet P (A.realization s t)) q n) := hw
    _ = sobolevEmbeddingConstant P 3*(weight ρ n*blockNorm P (toJet P (A.realization s t)) q n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (sobolevEmbeddingConstant_nonneg P 3)

/-- A genuine weighted Hq bound gives the literal pointwise Gevrey
estimate for every spatial/angular word, with radius reciprocal 1/ρ. -/
theorem pointField_wordSum_gevrey (s q N n : ℕ) (hq : 3 ≤ q)
    (hns : n+q ≤ s) (hnN : n ≤ N) (ρ C : ℝ) (hρ : 0 < ρ)
    (t : Icc (0 : ℝ) T) (hC : weightedNorm P q N ρ (A.realization s t) ≤ C)
    (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      (sobolevEmbeddingConstant P 3*C)*(ρ⁻¹)^n*(n.factorial : ℝ)^2 := by
  have hw := (A.pointField_wordSum_weighted s q N n hq hns hnN ρ hρ t x).trans
    (mul_le_mul_of_nonneg_left hC (sobolevEmbeddingConstant_nonneg P 3))
  have hd : (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      (sobolevEmbeddingConstant P 3*C)/weight ρ n := by
    apply (le_div_iff₀ (weight_pos hρ n)).mpr
    simpa only [mul_comm] using hw
  exact hd.trans_eq (by rw [weight, div_div_eq_mul_div, inv_pow]; ring)

theorem pointField_word_gevrey (s q N n : ℕ) (hq : 3 ≤ q)
    (hns : n+q ≤ s) (hnN : n ≤ N) (ρ C : ℝ) (hρ : 0 < ρ)
    (t : Icc (0 : ℝ) T) (hC : weightedNorm P q N ρ (A.realization s t) ≤ C)
    (w : Fin n → Fin 4) (x : LiftDomain P) :
    ‖iteratedFieldDerivative P w (A.pointField t) x‖ ≤
      (sobolevEmbeddingConstant P 3*C)*(ρ⁻¹)^n*(n.factorial : ℝ)^2 :=
  (single_le_sum (fun v _ => norm_nonneg (iteratedFieldDerivative P v (A.pointField t) x)) (mem_univ w)).trans
    (A.pointField_wordSum_gevrey s q N n hq hns hnN ρ C hρ t hC x)

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit


