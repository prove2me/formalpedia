-- Prove2me | Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
-- name    : EulerChunk3641_007b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T03:59:52.764989+00:00
-- url     : https://prove2.me/theorems/5290a363-8a7c-57c9-8d29-6d271d2cd893
-- title:
--   Euler blowup chunk 007b (#3641)
-- statement:
--   Chunk 007b of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Definitions.hex_bc.hex_28.Def_EulerChunk3641_006
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
section EulerChunkUnit

/-! One concrete stability budget compares every finite realization of the same prescribed data. -/

noncomputable section

namespace EulerAllOrderCorrectionBudget

open MeasureTheory Set EulerLiftedGradientSpace EulerLiftedPressure EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerAllOrderCorrectionData
  EulerCorrectionStabilityBudget EulerGevreyStabilityBudget

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine base-order data bounds construct the comparison budget at every Sobolev order of the coherent coefficient family. -/
def stabilityBudget {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A) (q : ℕ) :
    StabilityBudget period hT.le (A.atOrder period q) where
  metric := B.metric.metric
  continuous := B.metric.continuous
  derivative := B.metric.derivative
  hasDeriv := B.metric.hasDeriv
  c := B.metric.c
  c_pos := B.metric.c_pos
  symmetric := B.metric.symmetric
  coercive := B.metric.coercive
  inverse := B.metric.inverse
  bound := B.metric.bound
  first := B.metric.first
  time := B.metric.time
  linear := (B.spatial 6 le_rfl).A0
  quadratic := (B.spatial 6 le_rfl).A2
  bound_le t := (coefficientOperator_norm_le (B.metric.metric t).coefficient
    (B.metric.metric t).measurable (B.metric.metric t).bound (B.metric.metric t).norm_bound).trans
      (B.metric.bound_le t)
  first_le := B.metric.first_le
  time_le := B.metric.time_le
  linear_le t := (coefficient_bound_le_weighted period (A.linear.jet 8 t) 2 (B.radius t)
    ((B.spatial 6 le_rfl).radius_pos t)).trans ((B.spatial 6 le_rfl).linear t)
  quadratic_le t := (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    coefficient_bound_le_weighted period ((A.quadratic i).jet 8 t) 2 (B.radius t)
      ((B.spatial 6 le_rfl).radius_pos t))).trans ((B.spatial 6 le_rfl).quadratic t)

end EulerAllOrderCorrectionBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Constructed compatible inviscid corrections at every finite Sobolev order. -/

noncomputable section

namespace EulerAllOrderCorrectionFamily

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerCorrectionOperators EulerCorrectionEnergyData EulerAllOrderCorrectionData
  EulerAllOrderCorrectionBudget EulerCorrectionStabilityBudget EulerCorrectionLowerData
  EulerInviscidCorrectionCompatibility EulerGevreyMetricEstimate EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual finite-order correction chosen from the proved global nonlinear construction. -/
def solution {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)) :=
  Classical.choose (finite_exists period hT A B q hq)

/-- The constructed finite-order correction has zero initial trace. -/
theorem solution_initial {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) : solution period hT A B q hq ⟨0,le_rfl,hT.le⟩=0 :=
  (Classical.choose_spec (finite_exists period hT A B q hq)).1

/-- The constructed finite-order correction satisfies the actual lifted divergence constraint. -/
theorem solution_divergence {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (solution period hT A B q hq t) ∈ divergenceFreeSpace period A.κ A.direction :=
  (Classical.choose_spec (finite_exists period hT A B q hq)).2.1 t

/-- Every retained cutoff of the constructed correction has the proved common energy bound. -/
theorem solution_energy {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (P : ℕ) (hPN : P ≤ q-4) (hP : P+6 ≤ q+1) (t : Icc (0 : ℝ) T) :
    energyNorm period P hP (B.radius t) (B.metric.operatorPath period t)
      (solution period hT A B q hq t) ≤ B.delta/2 :=
  (Classical.choose_spec (finite_exists period hT A B q hq)).2.2.1 P hPN hP t

/-- The constructed correction satisfies the actual nonlinear projected-pressure equation at every interior time. -/
theorem solution_hasDerivAt {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT.le (solution period hT A B q hq) r))
      (value period (((A.atOrder period q).coefficients period hq).apply
        ⟨t,ht.1.le,ht.2.le⟩ (solution period hT A B q hq ⟨t,ht.1.le,ht.2.le⟩))) t :=
  (Classical.choose_spec (finite_exists period hT A B q hq)).2.2.2 t ht

/-- The separately constructed solutions are genuinely the same correction after restriction; uniqueness is proved from their actual equations. -/
theorem solution_compatible {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) :
    (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (solution period hT A B (q+1) (hq.trans (Nat.le_succ q))) = solution period hT A B q hq := by
  have hs : StabilityBudget period hT.le
      (lowerData period (A.atOrder period (q+1)) (A.metric.jet q) (A.linear.jet q)
        (fun i => (A.quadratic i).jet q) (A.metric.continuous q) (A.linear.continuous q)
        (fun i => (A.quadratic i).continuous q)) := by
    rw [A.lower_atOrder period q]
    exact stabilityBudget period hT A B q
  apply inviscid_corrections_compatible period hq T hT.le (A.atOrder period (q+1))
    (A.metric.jet q) (A.linear.jet q) (fun i => (A.quadratic i).jet q)
    (A.metric.continuous q) (A.linear.continuous q) (fun i => (A.quadratic i).continuous q)
    (solution period hT A B (q+1) (hq.trans (Nat.le_succ q)))
    (solution_hasDerivAt period hT A B (q+1) (hq.trans (Nat.le_succ q))) hs
    (solution period hT A B q hq)
  · simpa only [A.lower_atOrder period q] using solution_hasDerivAt period hT A B q hq
  · rw [solution_initial,solution_initial,map_zero]
  · intro t
    change value period (A.approximation.realization ((q+1)+1) t) ∈ _
    rw [A.approximation.value_eq]
    exact B.divergence t
  · exact solution_divergence period hT A B (q+1) (hq.trans (Nat.le_succ q))
  · exact solution_divergence period hT A B q hq

/-- Adjacent finite-order solutions have exactly the same underlying L² field. -/
theorem solution_value_succ {T : ℝ} (hT : 0 < T) (A : Data period T) (B : Budget period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (solution period hT A B (q+1) (hq.trans (Nat.le_succ q)) t) =
      value period (solution period hT A B q hq t) :=
  congrArg (fun f => value period (f t)) (solution_compatible period hT A B q hq)

end EulerAllOrderCorrectionFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine finite-Sobolev norms of the small four-component transport drift. -/

noncomputable section

namespace EulerSobolevDriftNorm

open MeasureTheory Filter EulerSobolev EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure
  EulerH6Nonlinear EulerJetProductBounds EulerSobolevGevreyOperators EulerSobolevWordLevel
  EulerFunctionalVelocity EulerStrongSmoothJet EulerVectorCylinder EulerRealCylinder
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Postcomposition of an actual derivative coordinate with the fixed drift map. -/
def driftWordOperator {s : ℕ} (L : Vector3 →L[ℝ] Domain 4) (w : SobolevWord s) :
    SobolevSpace period s →L[ℝ] Lp (Domain 4) 2 (liftMeasure period) :=
  (L.compLpL 2 (liftMeasure period)).comp (wordOperator period w)

/-- The exact sum of L² norms of drift derivatives at one total derivative order. -/
def driftLevelNorm {s : ℕ} (n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ w : Fin n → Fin 4, ‖L.compLpL 2 (liftMeasure period) ((toJet period u).word w)‖

/-- The drift norm at one external order, including all derivatives in the fixed base Sobolev block. -/
def driftBlockNorm {s : ℕ} (q n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ r ∈ Finset.range (q+1), driftLevelNorm period (n+r) L u

/-- The weighted genuine drift norm, retaining cancellations in the fixed velocity map. -/
def weightedDriftNorm {s : ℕ} (q N : ℕ) (ρ : ℝ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N+1), EulerPacketWeights.weight ρ n * driftBlockNorm period q n L u

theorem driftWordOperator_eq {s n : ℕ} (hn : n ≤ s) (L : Vector3 →L[ℝ] Domain 4)
    (w : Fin n → Fin 4) (u : SobolevSpace period s) :
    L.compLpL 2 (liftMeasure period) ((toJet period u).word w) =
      driftWordOperator period L ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩ u := by
  rw [toJet_word period u hn]
  rfl

theorem driftLevelNorm_nonneg {s : ℕ} (n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : 0 ≤ driftLevelNorm period n L u :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem driftBlockNorm_nonneg {s : ℕ} (q n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : 0 ≤ driftBlockNorm period q n L u :=
  Finset.sum_nonneg fun _ _ => driftLevelNorm_nonneg period _ L u

theorem weightedDriftNorm_nonneg {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) :
    0 ≤ weightedDriftNorm period q N ρ L u :=
  Finset.sum_nonneg fun n _ => mul_nonneg (EulerPacketWeights.weight_pos hρ n).le
    (driftBlockNorm_nonneg period q n L u)

/-- Valid drift coordinates are continuous on the complete finite Sobolev space. -/
theorem continuous_driftLevelNorm {s n : ℕ} (hn : n ≤ s) (L : Vector3 →L[ℝ] Domain 4) :
    Continuous (driftLevelNorm period (s := s) n L) := by
  unfold driftLevelNorm
  apply continuous_finsetSum
  intro w _
  simp_rw [driftWordOperator_eq period hn]
  exact (driftWordOperator period L ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩).continuous.norm

theorem continuous_driftBlockNorm {s q n : ℕ} (h : n+q ≤ s) (L : Vector3 →L[ℝ] Domain 4) :
    Continuous (driftBlockNorm period (s := s) q n L) := by
  apply continuous_finsetSum
  intro r hr
  exact continuous_driftLevelNorm period (by have := Finset.mem_range.mp hr; omega) L

/-- Joint continuity in radius and field follows directly from finite sums of continuous linear coordinates. -/
theorem continuous_weightedDriftNorm_pair {s : ℕ} (q N : ℕ) (hN : N+q ≤ s)
    (L : Vector3 →L[ℝ] Domain 4) :
    Continuous (fun p : ℝ × SobolevSpace period s => weightedDriftNorm period q N p.1 L p.2) := by
  apply continuous_finsetSum
  intro n hn
  have hw : Continuous (fun p : ℝ × SobolevSpace period s => EulerPacketWeights.weight p.1 n) := by
    unfold EulerPacketWeights.weight
    fun_prop
  exact hw.mul ((continuous_driftBlockNorm period
    (by have := Finset.mem_range.mp hn; omega : n+q ≤ s) L).comp continuous_snd)

theorem continuous_weightedDriftNorm {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ)
    (L : Vector3 →L[ℝ] Domain 4) : Continuous (weightedDriftNorm period (s := s) q N ρ L) :=
  (continuous_weightedDriftNorm_pair period q N hN L).comp (continuous_const.prodMk continuous_id)

/-- The drift norm is subadditive without discarding its directional cancellations. -/
theorem driftLevelNorm_add_le {s n : ℕ} (hn : n ≤ s) (L : Vector3 →L[ℝ] Domain 4)
    (u v : SobolevSpace period s) :
    driftLevelNorm period n L (u+v) ≤ driftLevelNorm period n L u + driftLevelNorm period n L v := by
  unfold driftLevelNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  simp_rw [driftWordOperator_eq period hn]
  rw [map_add]
  exact norm_add_le _ _

theorem weightedDriftNorm_add_le {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Vector3 →L[ℝ] Domain 4) (u v : SobolevSpace period s) :
    weightedDriftNorm period q N ρ L (u+v) ≤
      weightedDriftNorm period q N ρ L u + weightedDriftNorm period q N ρ L v := by
  unfold weightedDriftNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (EulerPacketWeights.weight_pos hρ n).le
  unfold driftBlockNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r hr => driftLevelNorm_add_le period
    (by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hr; omega) L u v

/-- The coarse comparison is used for the correction field, not for the prescribed drift. -/
theorem driftLevelNorm_le {s : ℕ} (n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) :
    driftLevelNorm period n L u ≤ ‖L‖ * levelNorm period (toJet period u) n := by
  rw [levelNorm_eq_words, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ =>
    ((L.compLpL 2 (liftMeasure period)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _))

theorem weightedDriftNorm_le_weightedNorm {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) :
    weightedDriftNorm period q N ρ L u ≤ ‖L‖ * weightedNorm period q N ρ u := by
  unfold weightedDriftNorm weightedNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h : driftBlockNorm period q n L u ≤ ‖L‖ * blockNorm period (toJet period u) q n := by
    unfold driftBlockNorm blockNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => driftLevelNorm_le period (n+r) L u
  exact (mul_le_mul_of_nonneg_left h (EulerPacketWeights.weight_pos hρ n).le).trans_eq (by ring)

omit [Fact (0 < period)] in
/-- Four contractive coordinate functionals assemble into a map of norm at most four. -/
theorem velocityMap_norm_le_four (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    ‖velocityMap L‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  calc
    ‖velocityMap L z‖ ≤ ∑ i : Fin 4, ‖velocityMap L z i‖ := EulerSobolevDerivativeNorm.norm_le_sum_coordinates 4 _
    _ ≤ ∑ _i : Fin 4, ‖z‖ := Finset.sum_le_sum fun i _ =>
      ((L i).le_opNorm z).trans (by simpa using mul_le_mul_of_nonneg_right (hL i) (norm_nonneg z))
    _ = _ := by simp

theorem weightedDriftNorm_velocityMap_le {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (u : SobolevSpace period s) :
    weightedDriftNorm period q N ρ (velocityMap L) u ≤ 4 * weightedNorm period q N ρ u :=
  (weightedDriftNorm_le_weightedNorm period q N ρ hρ (velocityMap L) u).trans
    (mul_le_mul_of_nonneg_right (velocityMap_norm_le_four L hL) (weightedNorm_nonneg period q N ρ hρ u))

section Classical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- External-word Sobolev blocks equal the sum over the corresponding total derivative orders. -/
theorem wordSobolevNorm_eq_total (q n : ℕ) (f : LiftDomain period → F) :
    wordSobolevNorm period q n f = ∑ r ∈ Finset.range (q+1),
      ∑ w : Fin (n+r) → Fin 4, (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal := by
  induction n generalizing f with
  | zero =>
    simp only [wordSobolevNorm_zero, liftSobolevNorm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.zero_add]
  | succ n ih =>
    rw [wordSobolevNorm_succ]
    simp_rw [ih]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [show n+1+r = (n+r)+1 by omega, ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv (EulerSpatialSobolevInverse.SpatialJet.wordSnocEquiv (n+r))
      (fun w => (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal)
      (fun v => (eLpNorm (iteratedFieldDerivative period v.2
        (EulerTransportDerivatives.fieldDerivative period (standardDirection v.1) f)) 2 (liftMeasure period)).toReal)
      (fun w => by
        change (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal =
          (eLpNorm (iteratedFieldDerivative period (Fin.init w)
            (EulerTransportDerivatives.fieldDerivative period (standardDirection (w (Fin.last (n+r)))) f)) 2
              (liftMeasure period)).toReal
        rw [word_init_last period w f])

end Classical

/-- Each postcomposed strong word agrees almost everywhere with the actual classical drift derivative. -/
theorem driftWord_ae {s n : ℕ} (hn : n ≤ s) (L : Vector3 →L[ℝ] Domain 4)
    (w : Fin n → Fin 4) (u : SobolevSpace period s) (f : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    (L.compLpL 2 (liftMeasure period) ((toJet period u).word w) : LiftDomain period → Domain 4)
      =ᵐ[liftMeasure period] iteratedFieldDerivative period w (L ∘ f) := by
  rw [iteratedFieldDerivative_postcomp period L w f hf]
  filter_upwards [L.coeFn_compLpL ((toJet period u).word w),
    jet_word_ae period hn (value period u) (toJet period u) w f hu hf] with x hx hy
  rw [hx, hy]
  rfl

theorem driftLevelNorm_eq_classical {s n : ℕ} (hn : n ≤ s) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) (f : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    driftLevelNorm period n L u = ∑ w : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period w (L ∘ f)) 2 (liftMeasure period)).toReal := by
  apply Finset.sum_congr rfl
  intro w _
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (driftWord_ae period hn L w u f hu hf))

/-- The rough drift block is exactly the classical external-word Sobolev norm on every smooth representative. -/
theorem driftBlockNorm_eq_classical {s q n : ℕ} (h : n+q ≤ s) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) (f : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    driftBlockNorm period q n L u = wordSobolevNorm period q n (L ∘ f) := by
  rw [wordSobolevNorm_eq_total]
  apply Finset.sum_congr rfl
  intro r hr
  exact driftLevelNorm_eq_classical period (by have := Finset.mem_range.mp hr; omega) L u f hu hf

/-- Exact representative identity for the finite weighted drift norm. -/
theorem weightedDriftNorm_eq_classical {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ)
    (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) (f : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    weightedDriftNorm period q N ρ L u =
      ∑ n ∈ Finset.range (N+1), EulerPacketWeights.weight ρ n * wordSobolevNorm period q n (L ∘ f) := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [driftBlockNorm_eq_classical period (by have := Finset.mem_range.mp hn; omega) L u f hu hf]

/-- Restriction of the finite Sobolev ambient space preserves each retained drift coordinate. -/
theorem driftLevelNorm_restrict {s t n : ℕ} (h : t ≤ s) (hn : n ≤ t)
    (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) :
    driftLevelNorm period n L (restrictOperator period h u) = driftLevelNorm period n L u := by
  apply Finset.sum_congr rfl
  intro w _
  rw [toJet_word period (restrictOperator period h u) hn, toJet_word period u (hn.trans h)]
  rfl

theorem weightedDriftNorm_restrict {s t : ℕ} (h : t ≤ s) (q N : ℕ) (hN : N+q ≤ t)
    (ρ : ℝ) (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) :
    weightedDriftNorm period q N ρ L (restrictOperator period h u) = weightedDriftNorm period q N ρ L u := by
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  exact driftLevelNorm_restrict period h
    (by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hr; omega) L u

theorem weightedDriftNorm_truncate {s : ℕ} (q N : ℕ) (hN : N+q ≤ s)
    (ρ : ℝ) (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period (s+1)) :
    weightedDriftNorm period q N ρ L (truncateOperator period s u) = weightedDriftNorm period q N ρ L u := by
  have he : truncateOperator period s u = restrictOperator period (Nat.le_succ s) u := by
    apply value_injective period
    rfl
  rw [he]
  exact weightedDriftNorm_restrict period (Nat.le_succ s) q N hN ρ L u

/-- Actual smooth approximations converge in the drift norm at every retained weighted cutoff. -/
theorem weightedDriftNorm_smoothApprox_tendsto {s : ℕ} (q N : ℕ) (hN : N+q ≤ s)
    (ρ : ℝ) (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) :
    Tendsto (fun n => weightedDriftNorm period q N ρ L
      (restrictOperator period (by omega : s ≤ s+3) (smoothApprox period s n u))) atTop
        (𝓝 (weightedDriftNorm period q N ρ L u)) :=
  ((continuous_weightedDriftNorm period q N hN ρ L).tendsto u).comp (smoothApprox_tendsto period u)

/-- A zero field has zero drift at every valid weighted cutoff. -/
theorem weightedDriftNorm_zero {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ)
    (L : Vector3 →L[ℝ] Domain 4) : weightedDriftNorm period q N ρ L (0 : SobolevSpace period s) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro r hr
  apply Finset.sum_eq_zero
  intro w _
  rw [driftWordOperator_eq period
    (by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hr; omega : n+r ≤ s), map_zero, norm_zero]

/-- Smoothing errors themselves tend to zero in the genuine drift norm. -/
theorem weightedDriftNorm_smoothApprox_sub_tendsto {s : ℕ} (q N : ℕ) (hN : N+q ≤ s)
    (ρ : ℝ) (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) :
    Tendsto (fun n => weightedDriftNorm period q N ρ L
      (restrictOperator period (by omega : s ≤ s+3) (smoothApprox period s n u) - u)) atTop (𝓝 0) := by
  have h := ((continuous_weightedDriftNorm period q N hN ρ L).tendsto (0 : SobolevSpace period s)).comp
    (by simpa only [sub_self] using (smoothApprox_tendsto period u).sub (tendsto_const_nhds (x := u)))
  simpa only [Function.comp_def, weightedDriftNorm_zero period q N hN ρ L] using h

end EulerSobolevDriftNorm
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine correction data with separate full-velocity and transport-drift bounds. -/

noncomputable section

namespace EulerDriftCorrectionBudget

open Set EulerCorrectionOperators EulerCorrectionEnergyData EulerQuadraticSource
  EulerSobolevDriftNorm EulerFunctionalVelocity EulerSobolevTransport
  EulerCylinderSobolevSpace EulerSobolevGevreyOperators

variable (period : ℝ) [Fact (0 < period)]

/-- The full coefficient budget is retained, while the actual small drift has its own envelope. -/
structure Budget {q : ℕ} {T : ℝ} (hq : 6 ≤ q+1)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (N : ℕ) (R : C(Icc (0 : ℝ) T, ℝ)) where
  /-- All full-velocity and coefficient norms, including the residual, are actual data bounds. -/
  full : SpatialBudget period hq D N R
  /-- The smaller bound used in the shrinking-radius slope. -/
  drift : ℝ
  /-- A norm envelope is nonnegative. -/
  drift_nonneg : 0 ≤ drift
  /-- The weighted norm of the actual four-component background drift. -/
  drift_bound : ∀ t, weightedDriftNorm period 6 N (R t)
    (velocityMap (velocityComponents D.κ D.direction)) (D.approximation t) ≤ drift

/-- Restricting the time interval preserves both actual norm bounds and all constants. -/
def Budget.restrict {q : ℕ} {T S : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) S)}
    {N : ℕ} {R : C(Icc (0 : ℝ) S, ℝ)}
    (B : Budget period hq D N R) (hTS : T ≤ S) :
    Budget period hq (D.comp period (timeInclusion hTS)) N (R.comp (timeInclusion hTS)) where
  full := EulerCorrectionBudgetRestriction.SpatialBudget.restrict period B.full hTS
  drift := B.drift
  drift_nonneg := B.drift_nonneg
  drift_bound t := B.drift_bound (timeInclusion hTS t)

/-- Only the correction field uses the coarse drift-to-velocity comparison. -/
theorem Budget.total_drift_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (B : Budget period hq D N R) (hN : N+6 ≤ (q+1)+1)
    (t : Icc (0 : ℝ) T) (e : SobolevSpace period ((q+1)+1)) :
    weightedDriftNorm period 6 N (R t)
        (velocityMap (velocityComponents D.κ D.direction)) (D.approximation t+e) ≤
      4 * (B.drift + weightedNorm period 6 N (R t) e) := by
  have he := weightedDriftNorm_velocityMap_le period 6 N (R t) (B.full.radius_pos t)
    (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) e
  have h := (weightedDriftNorm_add_le period 6 N hN (R t) (B.full.radius_pos t)
    (velocityMap (velocityComponents D.κ D.direction)) (D.approximation t) e).trans
    (add_le_add (B.drift_bound t) he)
  nlinarith only [h, B.drift_nonneg]

end EulerDriftCorrectionBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite correction families and input comparison bounds, independent of any Gevrey radius-loss budget. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerLiftedPressure EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerAllOrderCorrectionData
  EulerCorrectionStabilityBudget EulerGevreyStabilityBudget EulerVolterraConvolution

variable (period : ℝ) [Fact (0 < period)]

/-- One genuine inverse metric and actual base coefficient bounds provide stability at every finite Sobolev order.
No shrinking-radius condition or smallness of the approximate velocity is required. -/
def stabilityBudgetOfBase {T : ℝ} (hT : 0 < T) (A : Data period T)
    (K : MetricBudget period T hT.le (A.atOrder period 1))
    (R : C(Icc (0 : ℝ) T, ℝ))
    (S : SpatialBudget period (by norm_num : 6 ≤ 8) (A.atOrder period 8) 2 R)
    (q : ℕ) : StabilityBudget period hT.le (A.atOrder period q) where
  metric := K.metric
  continuous := K.continuous
  derivative := K.derivative
  hasDeriv := K.hasDeriv
  c := K.c
  c_pos := K.c_pos
  symmetric := K.symmetric
  coercive := K.coercive
  inverse := K.inverse
  bound := K.bound
  first := K.first
  time := K.time
  linear := S.A0
  quadratic := S.A2
  bound_le t := (coefficientOperator_norm_le (K.metric t).coefficient
    (K.metric t).measurable (K.metric t).bound (K.metric t).norm_bound).trans (K.bound_le t)
  first_le := K.first_le
  time_le := K.time_le
  linear_le t := (coefficient_bound_le_weighted period (A.linear.jet 8 t) 2 (R t)
    (S.radius_pos t)).trans (S.linear t)
  quadratic_le t := (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    coefficient_bound_le_weighted period ((A.quadratic i).jet 8 t) 2 (R t)
      (S.radius_pos t))).trans (S.quadratic t)

/-- Genuine input bounds sufficient to compare any finite solutions of the same prescribed data.
This contains no correction, compatibility, solution-energy or radius-loss assumption. -/
structure ComparisonData {T : ℝ} (hT : 0 < T) (A : Data period T) where
  /-- The actual common inverse metric and its time derivative. -/
  metric : MetricBudget period T hT.le (A.atOrder period 1)
  /-- A radius used solely to state the actual base coefficient bounds. -/
  radius : C(Icc (0 : ℝ) T, ℝ)
  /-- Genuine base-order spatial bounds; their background bounds need not be small. -/
  spatial : SpatialBudget period (by norm_num : 6 ≤ 8) (A.atOrder period 8) 2 radius
  /-- The prescribed approximate solution obeys the actual lifted divergence constraint. -/
  divergence : ∀ t, A.approximation.field t ∈ divergenceFreeSpace period A.κ A.direction

/-- The supplied genuine comparison data construct a stability budget at any order. -/
def ComparisonData.stabilityBudget {T : ℝ} {hT : 0 < T} {A : Data period T}
    (C : ComparisonData period hT A) (q : ℕ) : StabilityBudget period hT.le (A.atOrder period q) :=
  stabilityBudgetOfBase period hT A C.metric C.radius C.spatial q

/-- An actual finite-order correction family supplied by separate finite-existence theorems.
Only its paths, zero initial data, divergence constraints and literal PDEs are inputs; compatibility is not assumed. -/
structure FiniteFamily {T : ℝ} (hT : 0 < T) (A : Data period T) where
  /-- A genuine continuous finite Sobolev correction at each order. -/
  solution : ∀ q, 6 ≤ q → C(Icc (0 : ℝ) T, SobolevSpace period (q+1))
  /-- Every correction starts from zero. -/
  initial : ∀ q hq, solution q hq ⟨0, le_rfl, hT.le⟩ = 0
  /-- Every correction satisfies the actual lifted divergence constraint. -/
  divergence : ∀ q hq t, value period (solution q hq t) ∈ divergenceFreeSpace period A.κ A.direction
  /-- Every correction satisfies the literal projected inviscid equation at interior times. -/
  equation : ∀ q hq t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun r => value period (extendPath T hT.le (solution q hq) r))
      (value period (((A.atOrder period q).coefficients period hq).apply
        ⟨t, ht.1.le, ht.2.le⟩ (solution q hq ⟨t, ht.1.le, ht.2.le⟩))) t

/-- Choose an actual finite correction family from proved finite-existence statements.
This is an assembly helper conditional on finite existence, not an independent source existence theorem. -/
def finiteFamilyOfExists {T : ℝ} (hT : 0 < T) (A : Data period T)
    (H : ∀ q (hq : 6 ≤ q), ∃ e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
      e ⟨0, le_rfl, hT.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period A.κ A.direction) ∧
      ∀ t (ht : t ∈ Ioo 0 T),
        HasDerivAt (fun r => value period (extendPath T hT.le e r))
          (value period (((A.atOrder period q).coefficients period hq).apply
            ⟨t, ht.1.le, ht.2.le⟩ (e ⟨t, ht.1.le, ht.2.le⟩))) t) : FiniteFamily period hT A where
  solution q hq := Classical.choose (H q hq)
  initial q hq := (Classical.choose_spec (H q hq)).1
  divergence q hq := (Classical.choose_spec (H q hq)).2.1
  equation q hq := (Classical.choose_spec (H q hq)).2.2

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual all-order Gevrey input budgets with radius loss controlled by the transport drift. -/

noncomputable section

namespace EulerAllOrderDriftCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerAllOrderCorrectionData EulerCorrectionAssembly

variable (period : ℝ) [Fact (0 < period)]

/-- Genuine coherent input budgets for the drift-aware all-order correction theorem.
Full background norms enter the proved polynomial constants; only the actual transport drift enters the shrinking-radius slope. -/
structure Budget {T : ℝ} (hT : 0 < T) (A : Data period T) where
  /-- The actual common inverse metric and its genuine time derivative. -/
  metric : MetricBudget period T hT.le (A.atOrder period 1)
  /-- The common positive shrinking radius. -/
  radius : C(Icc (0 : ℝ) T, ℝ)
  /-- The common scalar dominating the proved nonlinear growth constants. -/
  growthCoefficient : ℝ
  /-- The desired common correction bound. -/
  delta : ℝ
  /-- The common initial radius. -/
  initialRadius : ℝ
  /-- Actual coefficient, full-velocity, drift and residual bounds at every construction order. -/
  spatial : ∀ q (hq : 6 ≤ q), EulerDriftCorrectionBudget.Budget period
    (hq.trans (by omega : q ≤ (q+1)+1)) (A.atOrder period ((q+1)+1)) (q-4) radius
  /-- The common scalar bounds each actual proved energy constant. -/
  growth_bound : ∀ q hq, combinedConstant period (spatial q hq).full
    (A.metricBudget period hT.le metric (q+1)) ≤ growthCoefficient
  /-- The target error is strictly positive. -/
  delta_pos : 0 < delta
  /-- The target error is at most one. -/
  delta_le_one : delta ≤ 1
  /-- The initial radius is strictly positive. -/
  radius_pos : 0 < initialRadius
  /-- The actual drift permits retention of half of the initial radius. -/
  decay : ∀ q hq, 2*growthCoefficient*((spatial q hq).drift+delta)*T ≤ initialRadius/2
  /-- The coefficient scale fits the initial radius. -/
  scale : ∀ q hq, initialRadius*(spatial q hq).full.Rc ≤ 1
  /-- The actual residual bound beats the genuine Gronwall factor. -/
  small : ∀ q hq, 2*(spatial q hq).full.residual*Real.exp (3*growthCoefficient*T) ≤ delta/2
  /-- The same actual radius is used at every order, with slope determined by the drift envelope. -/
  radius_eq : ∀ q hq t,
    radius t = initialRadius-2*growthCoefficient*((spatial q hq).drift+delta)*t.val
  /-- The prescribed approximation satisfies the actual lifted divergence constraint. -/
  divergence : ∀ t, A.approximation.field t ∈ divergenceFreeSpace period A.κ A.direction

/-- The drift-aware input budget provides the genuine comparison data required by finite-order uniqueness. -/
def Budget.comparisonData {T : ℝ} {hT : 0 < T} {A : Data period T}
    (B : Budget period hT A) : ComparisonData period hT A where
  metric := B.metric
  radius := B.radius
  spatial := (B.spatial 6 le_rfl).full
  divergence := B.divergence

end EulerAllOrderDriftCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual transport and pressure bounds retaining the small four-component drift norm. -/

noncomputable section

namespace EulerDriftPreservingTransport

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure EulerPacketWeights
  EulerSobolevGevreyOperators EulerSobolevWordLevel EulerSobolevTransport EulerSobolevL2Product
  EulerFunctionalVelocity EulerH6Nonlinear EulerVectorCylinder EulerExternalTransportCommutator
  EulerSobolevGevreyProduct EulerSobolevHeat EulerSobolevTransportCommutator
  EulerSobolevCoefficientPressure EulerGevreyPressureTransport
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual external commutator keeps the weighted norm of the four genuine drift components, including scale and tangency gains. -/
theorem weightedCommutator_drift_smooth {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    weightedCommutatorNorm period hs N hN ρ L hL u v ≤
      (productConstant period 3)*ρ⁻¹*
        (∑ n ∈ Finset.range (N+1), weight ρ n*wordSobolevNorm period 6 n (velocityMap L ∘ f))*
        weightedLoss period 6 N ρ v := by
  let b := velocityMap L ∘ f
  have hb := postcomp_smooth period (velocityMap L) f hf
  have hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (le_refl j) (velocityMap L) f hf (fun r _ a => hfL r a) w
  have heq : weightedCommutatorNorm period hs N hN ρ L hL u v =
      ∑ n ∈ Finset.range (N+1), weight ρ n*transportCommutatorNorm period n b g := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    exact externalCommutator_sumNorm period hs n.val w (by have := n.isLt; omega) L hL u v f g hu hv hf hg
  rw [heq]
  conv_rhs => rw [weightedLoss_eq_classical period 6 N (by omega) ρ v g hv hg]
  exact transportCommutator_weighted_bound period N ρ hρ b g hb hg hbL hgL

/-- The actual shifted coercive pressure bound retains the weighted drift norm instead of replacing it by the full vector-field norm. -/
theorem transportPressure_shifted_drift_smooth {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (4*M*productConstant period 3)*
        (∑ n ∈ Finset.range (N+2), weight ρ n*wordSobolevNorm period 6 n (velocityMap L ∘ f))*
        weightedLoss period 6 (N+1) ρ v := by
  let b := velocityMap L ∘ f
  have hb := postcomp_smooth period (velocityMap L) f hf
  have hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (le_refl j) (velocityMap L) f hf (fun r _ a => hfL r a) w
  have hp := nonlinear_pressure_shifted_bound period K (toJet period (transportBilinear period hs L hL u v))
    κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff b g hb hg hbL hgL
    (transport_ae_velocityMap period hs L hL u v f g hu hv hg)
  have heq : shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL u v) =
      ∑ n ∈ Finset.range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) * blockNorm period
        ((toJet period (transportBilinear period hs L hL u v)).solvePressure K κ m c hc hpos) 6 n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact congrArg (fun a : ℝ => ((n+1 : ℕ) : ℝ)*weight ρ (n+1)*a)
      (pressure_block_eq period (q := 6) (n := n) K κ m c hc hpos (transportBilinear period hs L hL u v)
        (by have := Finset.mem_range.mp hn; omega : n+6 ≤ s))
  rw [heq]
  conv_rhs => rw [weightedLoss_eq_classical period 6 (N+1) (by omega) ρ v g hv hg]
  exact hp

end EulerDriftPreservingTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Sharp drift-preserving transport and pressure estimates for actual finite Sobolev fields. -/

noncomputable section

namespace EulerSobolevDriftTransport

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure EulerPacketWeights
  EulerSobolevGevreyOperators EulerSobolevWordLevel EulerSobolevTransport EulerSobolevL2Product
  EulerFunctionalVelocity EulerH6Nonlinear EulerVectorCylinder EulerExternalTransportCommutator
  EulerSobolevGevreyProduct EulerSobolevHeat EulerSobolevTransportCommutator
  EulerSobolevCoefficientPressure EulerGevreyPressureTransport EulerSobolevDriftNorm EulerDriftPreservingTransport
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine finite-Sobolev commutator retains the actual small drift norm in its radius-loss factor. -/
theorem weightedCommutator_drift_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    weightedCommutatorNorm period hs N hN ρ L hL u v ≤
      (productConstant period 3)*ρ⁻¹*weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v := by
  let U : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n u)
  let V : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hpairs : Filter.Tendsto (fun n => (U n,V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
  have hC : Filter.Tendsto
      (fun p : SobolevSpace period (s+1) × SobolevSpace period (s+1) => weightedCommutatorNorm period hs N hN ρ L hL p.1 p.2)
      (𝓝 (u,v)) (𝓝 (weightedCommutatorNorm period hs N hN ρ L hL u v)) :=
    (continuous_weightedCommutatorNorm period hs N hN ρ L hL).tendsto (u,v)
  have hleft := hC.comp hpairs
  have hW : Continuous (weightedDriftNorm period (s := s+1) 6 N ρ (velocityMap L)) := continuous_weightedDriftNorm period 6 N (by omega) ρ (velocityMap L)
  have hY : Continuous (weightedLoss period (s := s+1) 6 N ρ) := continuous_weightedLoss period 6 N (by omega) ρ
  have hright : Filter.Tendsto (fun n => (productConstant period 3)*ρ⁻¹*weightedDriftNorm period 6 N ρ (velocityMap L) (U n)*weightedLoss period 6 N ρ (V n))
      Filter.atTop (𝓝 ((productConstant period 3)*ρ⁻¹*weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v)) :=
    ((hW.tendsto u |>.comp hU).const_mul ((productConstant period 3)*ρ⁻¹)).mul (hY.tendsto v |>.comp hV)
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  change weightedCommutatorNorm period hs N hN ρ L hL (U n) (V n) ≤
    productConstant period 3 * ρ⁻¹ * weightedDriftNorm period 6 N ρ (velocityMap L) (U n) * weightedLoss period 6 N ρ (V n)
  rw [weightedDriftNorm_eq_classical period 6 N (by omega) ρ (velocityMap L) (U n) f hf hfs]
  exact weightedCommutator_drift_smooth period hs N hN ρ hρ L hL (U n) (V n) f g hf hg hfs hgs hfL hgL

/-- The actual rough finite-Sobolev pressure estimate retains the small drift norm. -/
theorem transportPressure_shifted_drift {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (4*M*productConstant period 3)*weightedDriftNorm period 6 (N+1) ρ (velocityMap L) u*weightedLoss period 6 (N+1) ρ v := by
  let U : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n u)
  let V : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hpairs : Filter.Tendsto (fun n => (U n,V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
  have hP : Filter.Tendsto
      (fun p : SobolevSpace period (s+1) × SobolevSpace period (s+1) => transportPressure period hs K κ m c hc hpos L hL p.1 p.2)
      (𝓝 (u,v)) (𝓝 (transportPressure period hs K κ m c hc hpos L hL u v)) :=
    (transportPressure_continuous period hs K κ m c hc hpos L hL).tendsto (u,v)
  have hpress := hP.comp hpairs
  have hW5 : Continuous (shiftedPressureNorm period (s := s) N ρ) := continuous_shiftedPressureNorm period N hN ρ
  have hleft := (hW5.tendsto _).comp hpress
  have hW : Continuous (weightedDriftNorm period (s := s+1) 6 (N+1) ρ (velocityMap L)) := continuous_weightedDriftNorm period 6 (N+1) (by omega) ρ (velocityMap L)
  have hY : Continuous (weightedLoss period (s := s+1) 6 (N+1) ρ) := continuous_weightedLoss period 6 (N+1) (by omega) ρ
  have hright : Filter.Tendsto (fun n => (4*M*productConstant period 3)*weightedDriftNorm period 6 (N+1) ρ (velocityMap L) (U n)*weightedLoss period 6 (N+1) ρ (V n))
      Filter.atTop (𝓝 ((4*M*productConstant period 3)*weightedDriftNorm period 6 (N+1) ρ (velocityMap L) u*weightedLoss period 6 (N+1) ρ v)) :=
    ((hW.tendsto u |>.comp hU).const_mul (4*M*productConstant period 3)).mul (hY.tendsto v |>.comp hV)
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  change shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL (U n) (V n)) ≤
    (4*M*productConstant period 3) * weightedDriftNorm period 6 (N+1) ρ (velocityMap L) (U n) * weightedLoss period 6 (N+1) ρ (V n)
  rw [weightedDriftNorm_eq_classical period 6 (N+1) (by omega) ρ (velocityMap L) (U n) f hf hfs]
  exact transportPressure_shifted_drift_smooth period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff
    L hL (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerSobolevDriftTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual nonlinear correction forcing with distinct full-velocity and drift factors. -/

noncomputable section

namespace EulerDriftCorrectionForcing

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerPacketWeights EulerSobolevGevreyOperators
  EulerBaseWordMetric EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerGevreyMetricComparison
  EulerSobolevWordLevel EulerSobolevTransportCommutator EulerGevreyPressureEnergy EulerBasePressureCommutator
  EulerGevreyBaseTransport EulerGevreyForcingComponents EulerWeightedForcingAlgebra
  EulerGevreyPressureTransport EulerSobolevCoefficientPressure EulerH6Nonlinear EulerBaseTransportL2
  EulerGevreyCorrectionForcing EulerGevreyCorrectionBound EulerGevreyUniformConstants
  EulerSobolevDriftNorm EulerSobolevDriftTransport EulerFunctionalVelocity

variable (period : ℝ) [Fact (0 < period)]

/-- The nonlinear external pressure commutator keeps the actual drift norm at positive cutoff. -/
theorem nonlinear_externalPressure_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : (N+1)+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N+1 → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    externalPressureNorm period K (N+1) ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (8*Rc*M*productConstant period 3)*weightedDriftNorm period 6 (N+1) ρ (velocityMap L) u*weightedLoss period 6 (N+1) ρ v := by
  have hhalf : ρ*Rc ≤ 1/2 := by nlinarith [mul_nonneg hρ.le hRc]
  have hcN : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2 :=
    fun l hl hn => hcoeff l hl (by omega)
  have hp := transportPressure_shifted_drift period hs K κ m c hc hpos N (by omega) ρ Rc M hρ hRc hM hbase hsmall hcN L hL u v
  exact (externalPressureNorm_shifted period K N hN ρ Rc hρ hRc hhalf hcoeff _).trans
    ((mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hRc)).trans_eq (by ring))

/-- The sharp external pressure bound also includes zero cutoff. -/
theorem nonlinear_externalPressure_bound_all {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    externalPressureNorm period K N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (8*Rc*M*productConstant period 3)*weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v := by
  cases N with
  | zero => simp [externalPressureNorm, weightedLoss, commutatorBlock_zero]
  | succ N => exact nonlinear_externalPressure_bound period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff L hL u v


/-- Seven actual forcing arrays retain the sharp drift commutator factor. -/
theorem correctionForcing_raw_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f p0 p1 : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val) (correctionForcing period hs K K0 N hN L hL u v f p0 p1) ≤
      weightedNorm period 6 N ρ f + (productConstant period 3)*ρ⁻¹*weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v +
      (5461*baseTransportConstant period)*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v +
      externalPressureNorm period K N ρ p0 + basePressureNorm period K0 N hN ρ p0 +
      externalPressureNorm period K N ρ p1 + basePressureNorm period K0 N hN ρ p1 := by
  have h := forcing_seven_le ρ hρ (fun I : ExternalWord N => I.1.val)
    (-energyValues period 6 N hN f) (-externalTransportForcing period hs N hN L hL u v)
    (-baseTransportForcing period N hN L hL u v) (externalPressureForcing period K N hN p0)
    (basePressureForcing period K0 N hN p0) (externalPressureForcing period K N hN p1)
    (basePressureForcing period K0 N hN p1)
  simp only [weightedForcingSum_neg] at h
  have hS := sourceForcing_weighted_bound period N hN ρ hρ f
  have hE := (externalTransportForcing_bound period hs N hN ρ hρ L hL u v).trans
    (weightedCommutator_drift_bound period hs N hN ρ hρ L hL u v)
  have hB := baseTransportForcing_weighted_bound period N hN ρ hρ L hL u v
  have hP0 := externalPressureForcing_bound period K N hN ρ hρ p0
  have hQ0 := basePressureForcing_bound period K0 N hN ρ hρ p0
  have hP1 := externalPressureForcing_bound period K N hN ρ hρ p1
  have hQ1 := basePressureForcing_bound period K0 N hN ρ hρ p1
  exact h.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hS hE) hB) hP0) hQ0) hP1) hQ1)

/-- The full actual forcing with both genuine projected pressure solves obeys the spatial part of equation (19).
Every velocity derivative in the bound lies at or below the chosen cutoff. -/
theorem correctionForcing_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase5 : (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hbase6 : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val)
      (correctionForcing period hs K K0 N hN L hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f) (transportPressure period hs K κ m c hc hpos L hL u v)) ≤
      (1+2*M*(weightedCoefficient period K 6 N ρ + 448*baseCoefficientSum period K0))*weightedNorm period 6 N ρ f +
      (5461*baseTransportConstant period + (448*baseCoefficientSum period K0)*(8*M*(5460*lowerProductConstant period 3)))*
        weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v +
      ((productConstant period 3)*ρ⁻¹ + 8*Rc*M*productConstant period 3)*
        weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v := by
  let p0 := pressureSobolevOperator period K κ m c hc hpos f
  let p1 := transportPressure period hs K κ m c hc hpos L hL u v
  have h := correctionForcing_raw_bound period hs K K0 N hN ρ hρ L hL u v f p0 p1
  have hp0 := source_pressure_commutators period K K0 κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase6 hsmall hcoeff f
  have hp1e := nonlinear_externalPressure_bound_all period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase6 hsmall hcoeff L hL u v
  have hp1b := nonlinear_basePressure_bound period hs K K0 κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase5 hsmall hcoeff L hL u v
  change externalPressureNorm period K N ρ p0 + basePressureNorm period K0 N hN ρ p0 ≤ _ at hp0
  change externalPressureNorm period K N ρ p1 ≤ _ at hp1e
  change basePressureNorm period K0 N hN ρ p1 ≤ _ at hp1b
  nlinarith only [h, hp0, hp1e, hp1b]

/-- Uniform fixed-base constants preserve the separate drift norm. -/
theorem correctionForcing_uniform_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M B : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase5 : (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hbase6 : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (hB : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period K r ≤ B)
    (hB0 : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period K0 r ≤ B)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val)
      (correctionForcing period hs K K0 N hN L hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f) (transportPressure period hs K κ m c hc hpos L hL u v)) ≤
      sourceConstant B M*weightedNorm period 6 N ρ f +
        transportConstant period B M*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v +
        (productConstant period 3*ρ⁻¹+8*Rc*M*productConstant period 3)*weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v := by
  have hhalf : ρ*Rc ≤ 1/2 := by nlinarith [mul_nonneg hρ.le hRc]
  have hw := weightedCoefficient_uniform period K N ρ Rc B hρ hRc hhalf hB hcoeff
  have hb := baseCoefficientSum_le period K0 B hB0
  have hM0 : 0 ≤ M := by linarith
  have hsf : 1+2*M*(weightedCoefficient period K 6 N ρ+448*baseCoefficientSum period K0) ≤ sourceConstant B M := by
    have h := add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_left
      (add_le_add hw (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 448)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM0))
    exact h.trans_eq (by unfold sourceConstant; ring)
  have htf : 5461*baseTransportConstant period+(448*baseCoefficientSum period K0)*(8*M*(5460*lowerProductConstant period 3)) ≤
      transportConstant period B M := by
    have hp : 0 ≤ 8*M*(5460*lowerProductConstant period 3) :=
      mul_nonneg (mul_nonneg (by norm_num) hM0) (mul_nonneg (by norm_num) (lowerProductConstant_nonneg period 3))
    have h := add_le_add (le_refl (5461*baseTransportConstant period)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 448)) hp)
    exact h.trans_eq (by unfold transportConstant; ring)
  have h := correctionForcing_bound period hs K K0 κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase5 hbase6 hsmall hcoeff L hL u v f
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hsf (weightedNorm_nonneg period 6 N ρ hρ f))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htf (weightedNorm_nonneg period 6 N ρ hρ u))
      (weightedNorm_nonneg period 6 N ρ hρ v)))
    (le_refl _))

end EulerDriftCorrectionForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual nonlinear forcing with separate full-background and drift envelopes. -/

noncomputable section

namespace EulerDriftNonlinearEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound EulerGevreyNonlinearEstimate EulerSobolevDriftNorm EulerFunctionalVelocity

/-- The factor four is spent only on the correction drift, recovering the original uniform loss constant. -/
theorem drift_loss_absorption (P M Rc ρ B E Y D : ℝ)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hRc : 0 ≤ Rc) (hρ : 0 < ρ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hY : 0 ≤ Y) (hD : D ≤ 4*(B+E)) :
    (P*ρ⁻¹+8*Rc*M*P)*D*Y ≤ ((4+32*M)*P)*(ρ⁻¹+Rc)*(B+E)*Y := by
  have ha : 0 ≤ P*ρ⁻¹+8*Rc*M*P := by positivity
  have hc : 4*(P*ρ⁻¹+8*Rc*M*P) ≤ ((4+32*M)*P)*(ρ⁻¹+Rc) := by
    have h1 := mul_nonneg hP hRc
    have h2 := mul_nonneg (mul_nonneg hM hP) (inv_nonneg.mpr hρ.le)
    nlinarith only [h1,h2]
  calc
    _ ≤ (P*ρ⁻¹+8*Rc*M*P)*(4*(B+E))*Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD ha) hY
    _ = (4*(P*ρ⁻¹+8*Rc*M*P))*(B+E)*Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (add_nonneg hB hE)) hY

/-- Scalar assembly keeps the independent full-velocity and drift envelopes in their respective terms. -/
theorem polynomial_assembly (S T D Z B P B1 A0 A2 R E Y V F H : ℝ)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hV : V ≤ Z+E) (hF : F ≤ R+(P*B1+A0+2*A2*P*Z)*E+A2*P*E^2)
    (hH : H ≤ S*F+T*V*E+D*(B+E)*Y) :
    H ≤ S*R+(S*(P*B1+A0+2*A2*P*Z)+T*Z)*E+(S*A2*P+T)*E^2+D*(B+E)*Y := by
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF hS)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hT) hE)) (le_refl (D*(B+E)*Y))
  exact hH.trans (h.trans_eq (by ring))

variable (period : ℝ) [Fact (0 < period)]

/-- The literal seven-term Euler forcing has a scalar bound preserving the actual small background drift. -/
theorem correctionForcing_polynomial {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (KG : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (KG0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M B : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hbase5 : (EulerH6Pressure.CoefficientJet.restrict KG 5 (by omega)).pressureConstant c ≤ M)
    (hbase6 : (EulerH6Pressure.CoefficientJet.restrict KG 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period KG 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (hG : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period KG r ≤ B)
    (hG0 : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period KG0 r ≤ B)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SmoothCoefficient period) (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s C0)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period standardDirection s (C i))
    (z e : SobolevSpace period (s+1)) (r : SobolevSpace period s)
    (Z0 B0 B1 A0 A2 R : ℝ) (hA2 : 0 ≤ A2)
    (hz : weightedNorm period 6 N ρ z ≤ Z0)
    (hb : weightedDriftNorm period 6 N ρ (velocityMap L) z ≤ B0)
    (hdz : (∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i z)) ≤ B1)
    (hC0 : weightedCoefficient period K0 6 N ρ ≤ A0)
    (hC : (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) ≤ A2)
    (hr : weightedNorm period 6 N ρ r ≤ R) :
    let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
      (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val)
      (correctionForcing period hs KG KG0 N hN L hL (z+e) e f
        (pressureSobolevOperator period KG κ m c hc hpos f) (transportPressure period hs KG κ m c hc hpos L hL (z+e) e)) ≤
      sourceConstant B M*R+
      (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*Z0)+transportConstant period B M*Z0)*
        weightedNorm period 6 N ρ e+
      (sourceConstant B M*A2*productConstant period 3+transportConstant period B M)*(weightedNorm period 6 N ρ e)^2+
      lossConstant period M*(ρ⁻¹+Rc)*(B0+weightedNorm period 6 N ρ e)*weightedLoss period 6 N ρ e := by
  let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
    (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
  have hf := orderZeroSource_uniform period hs N hN ρ hρ L hL C0 K0 C K z e r Z0 B1 A0 A2 R hA2 hz hdz hC0 hC hr
  have hv := (weightedNorm_add_le period 6 N (by omega : N+6 ≤ s+1) ρ hρ z e).trans
    (add_le_add hz (le_refl (weightedNorm period 6 N ρ e)))
  have hB0 : 0 ≤ B0 := (weightedDriftNorm_nonneg period 6 N ρ hρ (velocityMap L) z).trans hb
  have heD := weightedDriftNorm_velocityMap_le period 6 N ρ hρ L hL e
  have hD : weightedDriftNorm period 6 N ρ (velocityMap L) (z+e) ≤
      4*(B0+weightedNorm period 6 N ρ e) := by
    have h := (weightedDriftNorm_add_le period 6 N (by omega : N+6 ≤ s+1) ρ hρ (velocityMap L) z e).trans
      (add_le_add hb heD)
    nlinarith only [h,hB0]
  have hraw := EulerDriftCorrectionForcing.correctionForcing_uniform_bound period hs KG KG0 κ m c hc hpos
    N hN ρ Rc M B hρ hRc hM hbase5 hbase6 hsmall hcoeff hG hG0 L hL (z+e) e f
  have hloss : (productConstant period 3*ρ⁻¹+8*Rc*M*productConstant period 3)*
      weightedDriftNorm period 6 N ρ (velocityMap L) (z+e)*weightedLoss period 6 N ρ e ≤
      lossConstant period M*(ρ⁻¹+Rc)*(B0+weightedNorm period 6 N ρ e)*weightedLoss period 6 N ρ e := by
    simpa only [lossConstant] using drift_loss_absorption (productConstant period 3) M Rc ρ B0
      (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e)
      (weightedDriftNorm period 6 N ρ (velocityMap L) (z+e))
      (productConstant_nonneg period 3) (by linarith) hRc hρ hB0
      (weightedNorm_nonneg period 6 N ρ hρ e) (weightedLoss_nonneg period 6 N ρ hρ e) hD
  have h := hraw.trans (add_le_add (le_refl _) hloss)
  exact polynomial_assembly (sourceConstant B M) (transportConstant period B M)
    (lossConstant period M*(ρ⁻¹+Rc)) Z0 B0 (productConstant period 3) B1 A0 A2 R
    (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e) (weightedNorm period 6 N ρ (z+e))
    (weightedNorm period 6 N ρ f) _
    (sourceConstant_nonneg hB (by linarith)) (transportConstant_nonneg period hB (by linarith))
    (weightedNorm_nonneg period 6 N ρ hρ e) hv hf h

end EulerDriftNonlinearEstimate
end
end EulerChunkUnit

section EulerChunkUnit

/-! Separate the full background norm from the drift norm in the radius-loss term. -/

noncomputable section

namespace EulerDriftEnergyConstants

open EulerGevreyCorrectionBound EulerGevreyMetricEstimate EulerGevreyGrowthCoefficient
  EulerNonlinearEnergyConstants

variable (period : ℝ) [Fact (0 < period)]

/-- The full velocity enters the zero-order coefficient; only the drift enters the loss term. -/
def forcingPolynomial (B M Z0 B0 B1 A0 A2 residual c Rc ρ X Y : ℝ) : ℝ :=
  sourceConstant B M * residual + linearCoefficient period B M Z0 B1 A0 A2 c * X +
    quadraticCoefficient period B M A2 c * X ^ 2 +
    lossCoefficient period M c * (ρ⁻¹ + Rc) * (B0 + X) * Y

/-- The existing polynomial growth constant absorbs the sharp drift forcing without
replacing its small drift envelope by the full background envelope. -/
theorem actual_scalar_bound (g0 g1 k B M Z0 B0 B1 A0 A2 c Rc ρ residual X Y b : ℝ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hk : 0 ≤ k) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hZ0 : 0 ≤ Z0) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0)
    (hA2 : 0 ≤ A2) (hc : 0 < c) (hRc : 0 ≤ Rc) (hρ : 0 < ρ)
    (hr : 0 ≤ residual) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let C := energyConstant period g0 g1 k B M Z0 B1 A0 A2 c
    (g0 + g1 * X) * X + b * Y +
        k * forcingPolynomial period B M Z0 B0 B1 A0 A2 residual c Rc ρ X Y ≤
      C * (X + X ^ 2 + residual) + (b + C * (ρ⁻¹ + Rc) * (B0 + X)) * Y := by
  obtain ⟨hl, hq, hd⟩ := coefficients_nonneg period B M Z0 B1 A0 A2 c
    hB hM hZ0 hB1 hA0 hA2 hc
  have hs := sourceConstant_nonneg hB hM
  have h := absorb_scalar_coefficients g0 g1 (k * sourceConstant B M)
    (k * linearCoefficient period B M Z0 B1 A0 A2 c)
    (k * quadraticCoefficient period B M A2 c) (k * lossCoefficient period M c)
    residual X Y B0 (ρ⁻¹ + Rc) (energyConstant period g0 g1 k B M Z0 B1 A0 A2 c)
    hg0 hg1 (mul_nonneg hk hs) (mul_nonneg hk hl) (mul_nonneg hk hq)
    (mul_nonneg hk hd) hr hX hY hB0 (add_nonneg (inv_nonneg.mpr hρ.le) hRc)
    (le_refl _) b
  calc
    _ = (g0 + g1 * X) * X + b * Y +
        ((k * sourceConstant B M) * residual +
        (k * linearCoefficient period B M Z0 B1 A0 A2 c) * X +
        (k * quadraticCoefficient period B M A2 c) * X ^ 2 +
        (k * lossCoefficient period M c) * (ρ⁻¹ + Rc) * (B0 + X) * Y) := by
      unfold forcingPolynomial
      ring
    _ ≤ _ := h

end EulerDriftEnergyConstants
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual correction forcing in metric energy with distinct full-background and small-drift budgets. -/

noncomputable section

namespace EulerDriftMetricForcing

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound EulerGevreyMetricEstimate EulerSobolevDriftNorm EulerFunctionalVelocity

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine seven-term correction forcing obeys the metric polynomial retaining the small drift envelope. -/
theorem correctionForcing_metric {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (KG : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (KG0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M B : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hbase5 : (EulerH6Pressure.CoefficientJet.restrict KG 5 (by omega)).pressureConstant c ≤ M)
    (hbase6 : (EulerH6Pressure.CoefficientJet.restrict KG 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period KG 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (hG : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period KG r ≤ B)
    (hG0 : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period KG0 r ≤ B)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SmoothCoefficient period) (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s C0)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period standardDirection s (C i))
    (z e : SobolevSpace period (s+1)) (r : SobolevSpace period s)
    (Z0 B0 B1 A0 A2 R : ℝ) (hA2 : 0 ≤ A2)
    (hz : weightedNorm period 6 N ρ z ≤ Z0)
    (hb : weightedDriftNorm period 6 N ρ (velocityMap L) z ≤ B0)
    (hdz : (∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i z)) ≤ B1)
    (hC0 : weightedCoefficient period K0 6 N ρ ≤ A0)
    (hC : (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) ≤ A2)
    (hr : weightedNorm period 6 N ρ r ≤ R)
    (KM : LiftL2 period →L[ℝ] LiftL2 period) (cM : ℝ) (hcM : 0 < cM)
    (hKM : ∀ v, cM^2*‖v‖^2 ≤ ⟪KM v,v⟫_ℝ) :
    let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
      (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val)
      (correctionForcing period hs KG KG0 N hN L hL (z+e) e f
        (pressureSobolevOperator period KG κ m c hc hpos f) (transportPressure period hs KG κ m c hc hpos L hL (z+e) e)) ≤
      EulerDriftEnergyConstants.forcingPolynomial period B M Z0 B0 B1 A0 A2 R cM Rc ρ
        (energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e)
        (energyLoss period N (by omega : N+6 ≤ s+1) ρ KM e) := by
  let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
    (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
  have h := EulerDriftNonlinearEstimate.correctionForcing_polynomial period hs KG KG0 κ m c hc hpos N hN ρ Rc M B hρ hRc hM hB
    hbase5 hbase6 hsmall hcoeff hG hG0 L hL C0 K0 C K z e r Z0 B0 B1 A0 A2 R hA2 hz hb hdz hC0 hC hr
  have hM0 : 0 ≤ M := by linarith
  have hP := productConstant_nonneg period 3
  have hz0 : 0 ≤ Z0 := (weightedNorm_nonneg period 6 N ρ hρ z).trans hz
  have hb0 : 0 ≤ B0 := (weightedDriftNorm_nonneg period 6 N ρ hρ (velocityMap L) z).trans hb
  have hb1 : 0 ≤ B1 := (Finset.sum_nonneg (fun i _ =>
    weightedNorm_nonneg period 6 N ρ hρ (derivativeOperator period s i z))).trans hdz
  have ha0 : 0 ≤ A0 := (weightedCoefficient_nonneg period K0 6 N ρ hρ).trans hC0
  have hsf := sourceConstant_nonneg hB hM0
  have htf := transportConstant_nonneg period hB hM0
  have hlf := lossConstant_nonneg period hM0
  have hlin : 0 ≤ sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*Z0)+
      transportConstant period B M*Z0 := by positivity
  have hquad : 0 ≤ sourceConstant B M*A2*productConstant period 3+transportConstant period B M := by positivity
  have hconv := metric_polynomial_conversion (sourceConstant B M)
    (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*Z0)+transportConstant period B M*Z0)
    (sourceConstant B M*A2*productConstant period 3+transportConstant period B M)
    (lossConstant period M*(ρ⁻¹+Rc)) R B0 (metricAmplification cM)
    (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e)
    (energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e) (energyLoss period N (by omega : N+6 ≤ s+1) ρ KM e) _
    hlin hquad (mul_nonneg hlf (add_nonneg (inv_nonneg.mpr hρ.le) hRc)) hb0 (metricAmplification_one_le hcM)
    (weightedNorm_nonneg period 6 N ρ hρ e) (weightedLoss_nonneg period 6 N ρ hρ e)
    (energyNorm_nonneg period N (by omega : N+6 ≤ s+1) ρ hρ KM e)
    (weightedNorm_le_energy period N (by omega : N+6 ≤ s+1) ρ hρ KM e cM hcM hKM)
    (weightedLoss_le_energy period N (by omega : N+6 ≤ s+1) ρ hρ KM e cM hcM hKM) h

  simpa only [EulerDriftEnergyConstants.forcingPolynomial,
    EulerNonlinearEnergyConstants.linearCoefficient, EulerNonlinearEnergyConstants.quadraticCoefficient,
    EulerNonlinearEnergyConstants.lossCoefficient, mul_assoc, mul_left_comm, mul_comm] using hconv

end EulerDriftMetricForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous energy majorants that retain the actual small transport drift. -/

noncomputable section

namespace EulerDriftEnergyMajorants

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerTimeLpSubintervalBound
  EulerVolterraConvolution EulerDriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The sharp polynomial is evaluated on the actual continuous metric energy paths. -/
def forcingMajorant {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N+6 ≤ q+1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, ℝ) := by
  let X := energyPath period N hN T R (K.operatorPath period) e
  let Y := lossPath period N hN T R (K.operatorPath period) e
  refine ⟨fun t => EulerDriftEnergyConstants.forcingPolynomial period
    S.full.B S.full.M S.full.B0 S.drift S.full.B1 S.full.A0 S.full.A2
    S.full.residual K.c S.full.Rc (R t) (X t) (Y t), ?_⟩
  have hi : Continuous (fun t => (R t)⁻¹) :=
    R.continuous.inv₀ (fun t => (S.full.radius_pos t).ne')
  unfold EulerDriftEnergyConstants.forcingPolynomial
  fun_prop

/-- The genuine scalar majorant retains full velocity only in terms with no derivative loss. -/
def correctionRhs {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N+6 ≤ q+1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (Rdot : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, ℝ) :=
  scalarEnergyRhs T (growthPath period S.full hN K e)
    (radiusLossPath R Rdot S.full.radius_pos) (ContinuousMap.const _ (K.multiplier period))
    (energyPath period N hN T R (K.operatorPath period) e)
    (lossPath period N hN T R (K.operatorPath period) e)
    (forcingMajorant period S hN K e)

/-- The source's radius-loss factor uses the drift envelope, with the unchanged full-data growth constant. -/
theorem correctionRhs_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N+6 ≤ q+1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (Rdot : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    let X := energyPath period N hN T R (K.operatorPath period) e t
    let Y := lossPath period N hN T R (K.operatorPath period) e t
    let C := combinedConstant period S.full K
    correctionRhs period S hN K Rdot e t ≤ C * (X + X ^ 2 + S.full.residual) +
      (Rdot t / R t + C * ((R t)⁻¹ + S.full.Rc) * (S.drift + X)) * Y := by
  obtain ⟨hg0, hg1, hk⟩ := K.constants_nonneg period S.full.B0 S.full.B0_nonneg
  exact EulerDriftEnergyConstants.actual_scalar_bound period
    (K.growth0 period S.full.B0) (K.growth1 period) (K.multiplier period)
    S.full.B S.full.M S.full.B0 S.drift S.full.B1 S.full.A0 S.full.A2 K.c
    S.full.Rc (R t) S.full.residual
    (energyPath period N hN T R (K.operatorPath period) e t)
    (lossPath period N hN T R (K.operatorPath period) e t) (Rdot t / R t)
    hg0 hg1 hk S.full.B_nonneg (zero_le_one.trans S.full.M_one_le)
    S.full.B0_nonneg S.drift_nonneg S.full.B1_nonneg S.full.A0_nonneg
    S.full.A2_nonneg K.c_pos S.full.Rc_nonneg (S.full.radius_pos t)
    S.full.residual_pos.le (energy_nonneg period S.full hN K e t)
    (loss_nonneg period S.full hN K e t)

end EulerDriftEnergyMajorants
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual time-dependent correction forcing obeys the sharp drift majorant. -/

noncomputable section

namespace EulerDriftCorrectionEnergyBound

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerCorrectionOperators
  EulerCorrectionEnergyTime EulerEnergyMetricPaths EulerGevreyMetricEstimate
  EulerH6Pressure EulerSobolevGevreyOperators EulerSobolevTransportCommutator
  EulerSobolevTransport EulerH6Nonlinear EulerGevreyMetricComparison EulerTimeLp
  EulerVolterraConvolution EulerSobolevWordValueIdentity EulerRegularizedTopBlocks
  EulerGevreyOrderZero EulerTimeCorrectionSource EulerWeightedCylinderEnergy
  EulerCorrectionEnergyData EulerDriftCorrectionBudget EulerDriftEnergyMajorants
  EulerFunctionalVelocity EulerSobolevDriftNorm
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual correction array is controlled by the continuous drift majorant,
independently of its auxiliary higher-Sobolev representative. -/
theorem correctionArray_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N+6 ≤ q+1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (V : SobolevSpace period ((q+1)+1)) (τ : Icc (0 : ℝ) T)
    (hV : truncateOperator period (q+1) V = e τ) :
    weightedForcingSum (R τ) (fun I : ExternalWord N => I.1.val)
      (correctionArray period hq D (baseMetricJet period hq D) N hN e V τ) ≤
        forcingMajorant period S hN K e τ := by
  have h := EulerDriftMetricForcing.correctionForcing_metric period hq
    (D.metric.jet τ) (baseMetricJet period hq D τ)
    D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos τ)
    N hN (R τ) S.full.Rc S.full.M S.full.B (S.full.radius_pos τ)
    S.full.Rc_nonneg S.full.M_one_le S.full.B_nonneg
    (S.full.inverse_five τ) (S.full.inverse_six τ) (S.full.radius_small τ)
    (S.full.metric_derivatives τ) (S.full.metric_base τ) (S.full.base_bound period τ)
    (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (D.linear.coefficient τ) (D.linear.jet τ)
    (fun i => (D.quadratic i).coefficient τ) (fun i => (D.quadratic i).jet τ)
    (D.approximation τ) V (D.residual τ)
    S.full.B0 S.drift S.full.B1 S.full.A0 S.full.A2 S.full.residual S.full.A2_nonneg
    (S.full.background τ) (S.drift_bound τ) (S.full.background_derivative τ)
    (S.full.linear τ) (S.full.quadratic τ) (S.full.residual_bound τ)
    (K.operatorPath period τ) K.c K.c_pos (K.operator_coercive period τ)
  have hv : value period V = value period (e τ) := congrArg (value period) hV
  rw [energyNorm_of_value_eq period N (by omega) hN (R τ) (K.operatorPath period τ) V (e τ) hv,
    energyLoss_of_value_eq period N (by omega) hN (R τ) (K.operatorPath period τ) V (e τ) hv] at h
  simpa only [correctionArray, lowerOrderPath, orderZeroPath, ContinuousMap.coe_mk,
    CoefficientPath.operatorPath, EulerGevreyPressureTransport.transportPressure, hV,
    forcingMajorant, energyPath_apply, lossPath_apply] using h

/-- The full Bochner forcing inherits the drift bound from the actual spatial fields. -/
theorem weightedCorrectionForcing_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N+6 ≤ q+1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e))
      Filter.atTop (𝓝 U)) :
    (weightedCorrectionForcing period hq T hT D hG N hN R e U : ℝ → ℝ) ≤ᵐ[timeMeasure T]
      extendPath T hT (forcingMajorant period S hN K e) := by
  filter_upwards [weightedCorrectionForcing_ae period hq T hT D hG
    (baseMetricJet period hq D) N hN R e U hU,
    reindexMaximalTime_restriction period T hT e U hU] with t hforce hv
  exact hforce.le.trans (correctionArray_bound period S hN K e
    (reindexMaximalTime period q T U t) (projIcc 0 T hT t) hv)

end EulerDriftCorrectionEnergyBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual nonlinear correction mild solutions obey the drift-sensitive integral energy estimate. -/

noncomputable section

namespace EulerDriftCorrectionMildEnergy

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyRestriction EulerCorrectionEnergyTime EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerMildMajorantEnergy EulerEnergyWordCoordinates
  EulerTimeLpSubintervalBound EulerTimeLp EulerVolterraConvolution EulerSobolevHeat EulerSobolevMaximalRegularity
  EulerDriftCorrectionBudget EulerDriftEnergyMajorants
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual nonlinear lower mild equation yields the full energy-order scalar integral bound on every subinterval.
Maximal regularity, the higher nonlinear source, the pressure, and their constraints are all constructed or proved inside the argument. -/
theorem correction_mild_integral {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (R Rdot : C(Icc (0 : ℝ) T, ℝ))
    (S : Budget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period T hT D)
    (hRd : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath T hT R) (extendPath T hT Rdot t) t)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (e₀ : SobolevSpace period (q+1))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      e t = heatOperator period (q+1) (2*ν*t.val).toNNReal e₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e) (t.val-r)))
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction)
    (s t : ℝ) (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    energyPath period N hN T R (K.operatorPath period) e ⟨t,h0s.trans hst,htT⟩ -
      energyPath period N hN T R (K.operatorPath period) e ⟨s,h0s,hst.trans htT⟩ ≤
      ∫ r in s..t, extendPath T hT (correctionRhs period S hN K Rdot e) r := by
  let Dlow := lowerData period D KG KL KQ hGq hLq hQq
  let f := forcingPath period hq Dlow e
  let p := pressurePath period hq Dlow e
  obtain ⟨U,hU⟩ := exists_maximal_mild_limit period ν hν T hT e₀ f e hsol
  let F := sourceTime period (by omega : 6 ≤ q+1) T hT D e U
  let P := signedPressureTime period (by omega : 6 ≤ q+1) T hT D e U
  let X := energyPath period N hN T R (K.operatorPath period) e
  let Y := lossPath period N hN T R (K.operatorPath period) e
  let k : C(Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ (K.multiplier period)
  have hF := sourceTime_restriction period hq T hT D KG KL KQ hGq hLq hQq e U hU
  have hP := signedPressureTime_restriction period hq T hT D KG KL KQ hGq hLq hQq e U hU
  have henergy := mild_majorized_energy_subinterval period (by omega : 3 ≤ q+1) T hT s t h0s hst htT
    energyLength energyWord (energyLength_le hN) (fun I : EulerGevreyMetricComparison.ExternalWord N => I.1.val)
    ν hν D.κ D.direction K.c K.c_pos R Rdot S.full.radius_pos hRd K.metric D.metric.coefficient
    K.continuous hG K.derivative K.hasDeriv K.symmetric K.coercive K.inverse
    (fun τ => metricVelocityBound period K.c S.full.B0 (X τ)) (velocityPath period D e) e e₀ f p hsol he
    (pressurePath_gradient period hq Dlow e)
    (velocity_divergenceFree period D e hz he) (velocity_bound period S.full hN K e)
    U F P hU hF hP (growthPath period S.full hN K e) (radiusLossPath R Rdot S.full.radius_pos) k
    (growthPath_bound period S.full hN K e ν hν1) (fun _ => rfl)
    (fun τ => div_le_div_of_nonneg_right (K.bound_le τ) K.c_pos.le)
  have hforce := EulerDriftCorrectionEnergyBound.weightedCorrectionForcing_bound period S hN K hG e U hU
  have hk : ∀ τ, 0 ≤ k τ := fun _ => (K.constants_nonneg period S.full.B0 S.full.B0_nonneg).2.2
  exact scalar_rhs_subinterval T hT s t h0s hst htT
    (growthPath period S.full hN K e) (radiusLossPath R Rdot S.full.radius_pos) k X Y
    (forcingMajorant period S hN K e) hk
    (weightedCorrectionForcing period (by omega : 6 ≤ q+1) T hT D hG N hN R e U) hforce henergy

end EulerDriftCorrectionMildEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear viscous correction closes its shrinking-radius Gevrey bootstrap from the constructed mild equation. -/

noncomputable section

namespace EulerDriftCorrectionBootstrap

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerCorrectionMildEnergy EulerCorrectionEnergyScalar
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerTimeLp EulerVolterraConvolution EulerSobolevHeat
  EulerIntegralEnergyBootstrap
open EulerDriftCorrectionBudget EulerDriftEnergyMajorants EulerCorrectionEnergyBootstrap
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every actual zero-initial nonlinear correction mild solution satisfies the closed Gevrey estimate.
The proof derives its full-order all-subinterval energy inequality, source bound, pressure cancellation, and maximal regularity rather than assuming them. -/
theorem correction_mild_bootstrap {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (R Rdot : C(Icc (0 : ℝ) T, ℝ))
    (S : Budget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period T hT D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period S.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(S.drift+Δ)*T ≤ ρ0/2) (hscale : ρ0*S.full.Rc ≤ 1)
    (hsmall : 2*S.full.residual*Real.exp (3*C*T) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(S.drift+Δ)*t.val)
    (hRdot : ∀ t, Rdot t = -2*C*(S.drift+Δ))
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      e t = heatOperator period (q+1) (2*ν*t.val).toNNReal 0 +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e) (t.val-r)))
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∀ t : Icc (0 : ℝ) T,
      energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ 2*S.full.residual*Real.exp (3*C*t.val) ∧
      energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ Δ/2 := by
  let X := energyPath period N hN T R (K.operatorPath period) e
  let Y := lossPath period N hN T R (K.operatorPath period) e
  let A := EulerDriftEnergyMajorants.correctionRhs period S hN K Rdot e
  have hCp : 0 < C := (combinedConstant_pos period S.full K).trans_le hC
  have hRd : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath T hT R) (extendPath T hT Rdot t) t := by
    intro t ht
    exact affine_radius_derivative T hT R Rdot ρ0 (2*C*(S.drift+Δ)) hR
      (fun τ => (hRdot τ).trans (by ring)) t ht
  have hinit : extendPath T hT X 0 ≤ 2*S.full.residual := by
    have he0 := zero_mild_trace period ν hν T hT
      (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e) e hsol
    change X (projIcc 0 T hT 0) ≤ _
    rw [projIcc_of_mem hT ⟨le_rfl,hT⟩]
    change energyPath period N hN T R (K.operatorPath period) e ⟨0,le_rfl,hT⟩ ≤ _
    rw [energyPath_apply,he0,energyNorm_zero]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) S.full.residual_pos.le
  have hint : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      extendPath T hT X t-extendPath T hT X s ≤ ∫ r in s..t, extendPath T hT A r := by
    intro s hs t ht hst
    have h := EulerDriftCorrectionMildEnergy.correction_mild_integral period hq T hT D KG KL KQ hGq hLq hQq hG N hN R Rdot S K hRd
      ν hν hν1 0 e hsol hz he s t hs.1 hst ht.2
    change X (projIcc 0 T hT t)-X (projIcc 0 T hT s) ≤ _
    rw [projIcc_of_mem hT ht,projIcc_of_mem hT hs]
    exact h
  have hineq : ∀ t ∈ Ico (0 : ℝ) T,
      extendPath T hT A t ≤ C*(extendPath T hT X t+(extendPath T hT X t)^2+S.full.residual)+
        ((-2*C*(S.drift+Δ))/(ρ0-2*C*(S.drift+Δ)*t)+
          C*((ρ0-2*C*(S.drift+Δ)*t)⁻¹+S.full.Rc)*(S.drift+extendPath T hT X t))*extendPath T hT Y t := by
    intro t ht
    let τ : Icc (0 : ℝ) T := ⟨t,ht.1,ht.2.le⟩
    have h := EulerDriftEnergyMajorants.correctionRhs_bound period S hN K Rdot e τ
    have h' := raise_energy_constant (combinedConstant period S.full K) C (X τ) (Y τ) S.full.residual
      (Rdot τ/R τ) ((R τ)⁻¹+S.full.Rc) S.drift hC (energy_nonneg period S.full hN K e τ)
      (loss_nonneg period S.full hN K e τ) S.full.residual_pos.le
      (add_nonneg (inv_nonneg.mpr (S.full.radius_pos τ).le) S.full.Rc_nonneg) S.drift_nonneg
    have hh := h.trans h'
    change A (projIcc 0 T hT t) ≤ C*(X (projIcc 0 T hT t)+(X (projIcc 0 T hT t))^2+S.full.residual)+
      ((-2*C*(S.drift+Δ))/(ρ0-2*C*(S.drift+Δ)*t)+C*((ρ0-2*C*(S.drift+Δ)*t)⁻¹+S.full.Rc)*
        (S.drift+X (projIcc 0 T hT t)))*Y (projIcc 0 T hT t)
    rw [projIcc_of_mem hT ⟨ht.1,ht.2.le⟩]
    simpa only [hR τ,hRdot τ] using hh
  have hclosed := close_integral_energy_estimate (extendPath T hT X) (extendPath T hT A) (extendPath T hT Y)
    C S.drift Δ S.full.residual ρ0 T S.full.Rc hCp S.drift_nonneg hΔ hΔ1 S.full.residual_pos hρ0 hT S.full.Rc_nonneg hdecay hscale hsmall
    (extendPath_continuous T hT X).continuousOn (extendPath_continuous T hT A).continuousOn hinit hint
    (fun t _ => loss_nonneg period S.full hN K e (projIcc 0 T hT t)) hineq
  intro t
  have h := hclosed t.val t.property
  change X (projIcc 0 T hT t.val) ≤ _ ∧ X (projIcc 0 T hT t.val) ≤ _ at h
  rw [projIcc_of_mem hT t.property] at h
  simpa only [X,energyPath_apply] using h

end EulerDriftCorrectionBootstrap
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear Gevrey bootstrap applies uniformly to every partial correction solution. -/

noncomputable section

namespace EulerDriftPartialCorrectionBootstrap

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerCorrectionEnergyBootstrap
  EulerCorrectionBudgetRestriction EulerCorrectionContinuation EulerGevreyMetricEstimate
  EulerQuadraticSource EulerVolterraConvolution EulerSobolevHeat
open EulerDriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every actual partial solution inherits the same quantitative shrinking-radius estimate from the fixed global data. -/
theorem partial_correction_bootstrap {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 ≤ S)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (R : C(Icc (0 : ℝ) S,ℝ))
    (B : Budget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period S hS D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.drift+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.full.Rc ≤ 1)
    (hsmall : 2*B.full.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.drift+Δ)*t.val)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hsol : ∀ t, e t = quadraticDuhamel period ν hν hT hTS
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) :
    ∀ t : Icc (0 : ℝ) T,
      energyNorm period N hN (R (timeInclusion hTS t)) (K.operatorPath period (timeInclusion hTS t)) (e t)
        ≤ 2*B.full.residual*Real.exp (3*C*t.val) ∧
      energyNorm period N hN (R (timeInclusion hTS t)) (K.operatorPath period (timeInclusion hTS t)) (e t) ≤ Δ/2 := by
  let f := timeInclusion hTS
  let Dt := D.comp period f
  let Bt := EulerDriftCorrectionBudget.Budget.restrict period B hTS
  let Kt := EulerCorrectionBudgetRestriction.MetricBudget.restrict period K hT hTS
  let Rt := R.comp f
  let Rd : C(Icc (0 : ℝ) T,ℝ) := ContinuousMap.const _ (-2*C*(B.drift+Δ))
  have hCp : 0 < C := (combinedConstant_pos period B.full K).trans_le hC
  have hB0 := B.drift_nonneg
  have hr := B.full.residual_pos
  have hdecayT : 2*C*(B.drift+Δ)*T ≤ ρ0/2 :=
    (mul_le_mul_of_nonneg_left hTS (by positivity : 0 ≤ 2*C*(B.drift+Δ))).trans hdecay
  have hsmallT : 2*B.full.residual*Real.exp (3*C*T) ≤ Δ/2 := by
    apply le_trans _ hsmall
    gcongr
  have he := correction_mild_divergenceFree period hq ν hν hT hTS
    (lowerData period D KG KL KQ hGq hLq hQq) e hsol
  have ht := EulerDriftCorrectionBootstrap.correction_mild_bootstrap period hq T hT Dt
    (fun t => KG (f t)) (fun t => KL (f t)) (fun i t => KQ i (f t))
    (hGq.comp f.continuous) (hLq.comp f.continuous) (fun i => (hQq i).comp f.continuous)
    (hG.comp f.continuous) N hN Rt Rd Bt Kt C Δ ρ0 hC hΔ hΔ1 hρ0
    hdecayT hscale hsmallT (fun t => hR (f t)) (fun _ => rfl) ν hν hν1 e
    (fun t => hsol t) (fun t => hz (f t)) he
  exact ht

end EulerDriftPartialCorrectionBootstrap
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual global-in-time viscous correction from concrete Gevrey coefficient and residual budgets. -/

noncomputable section

namespace EulerDriftGlobalGevreyCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerDriftPartialCorrectionBootstrap
  EulerCorrectionContinuation EulerGevreyMetricEstimate EulerGevreyPathNorm EulerEnergyMetricPaths
  EulerQuadraticSource EulerPacketWeights
open EulerDriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Concrete coefficient and residual bounds yield an actual viscous correction throughout the prescribed interval.
The a-priori energy estimate and the continuation bound are proved inside this theorem, not supplied as hypotheses. -/
theorem exists_global_gevrey_correction {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (hNfull : q+1 ≤ N+6) (R : C(Icc (0 : ℝ) S,ℝ))
    (B : Budget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.drift+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.full.Rc ≤ 1)
    (hsmall : 2*B.full.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.drift+Δ)*t.val)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      e ⟨0,le_rfl,hS.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      (∀ t, e t = quadraticDuhamel period ν hν hS.le le_rfl
        ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) ∧
      (∀ t, energyNorm period N hN (R t) (K.operatorPath period t) (e t)
          ≤ 2*B.full.residual*Real.exp (3*C*t.val) ∧
        energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ Δ/2) ∧
      ‖e‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N := by
  let δ := min (ρ0/2) 1
  let M := metricAmplification K.c*(Δ/2)/weight δ N
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have ha : 0 ≤ metricAmplification K.c :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (metricAmplification_one_le K.c_pos)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg ha (by positivity)) (weight_pos hδ N).le
  have hCp : 0 < C := (combinedConstant_pos period B.full K).trans_le hC
  have hcoef : 0 ≤ 2*C*(B.drift+Δ) := by have := B.drift_nonneg; positivity
  have hrad (t : Icc (0 : ℝ) S) : δ ≤ R t := by
    rw [hR t]
    apply (min_le_left (ρ0/2) 1).trans
    have hm := mul_le_mul_of_nonneg_left t.property.2 hcoef
    linarith
  have hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))),
      (∀ t, e t = quadraticDuhamel period ν hν hT hTS
        ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) → ‖e‖ ≤ M := by
    intro T hT hTS e hsol
    have hb := EulerDriftPartialCorrectionBootstrap.partial_correction_bootstrap period hq S hS.le D KG KL KQ hGq hLq hQq hG
      N hN R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR ν hν hν1 hz T hT hTS e hsol
    apply norm_le_of_energy_bound period N hN hNfull T (R.comp (timeInclusion hTS))
      ((K.operatorPath period).comp (timeInclusion hTS)) e K.c δ (Δ/2) K.c_pos hδ hδ1 (by positivity)
      (fun t => hrad (timeInclusion hTS t)) (fun t => K.operator_coercive period (timeInclusion hTS t))
    intro t
    rw [energyPath_apply]
    exact (hb t).2
  obtain ⟨e,he,hi,hd,hsol⟩ := exists_global_correction_of_bound period hq ν hν S hS M hM
    (lowerData period D KG KL KQ hGq hLq hQq) hbound
  have hb := EulerDriftPartialCorrectionBootstrap.partial_correction_bootstrap period hq S hS.le D KG KL KQ hGq hLq hQq hG
    N hN R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR ν hν hν1 hz S hS.le le_rfl e hsol
  exact ⟨e,hi,hd,hsol,hb,he⟩

end EulerDriftGlobalGevreyCorrection
end
end EulerChunkUnit


