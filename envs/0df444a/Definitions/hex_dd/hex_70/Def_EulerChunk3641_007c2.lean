-- Prove2me | Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
-- name    : EulerChunk3641_007c2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T04:23:29.991929+00:00
-- url     : https://prove2.me/theorems/dd708099-9137-55c4-ab16-9ce54fceb137
-- title:
--   Euler blowup chunk 007c2 (#3641)
-- statement:
--   Chunk 007c2 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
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
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
section EulerChunkUnit

/-! A common actual smooth lifted correction assembled from finite solves and proved uniqueness. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerAllOrderCorrectionData
  EulerVolterraConvolution EulerMetricTransport EulerTransportDerivatives
  EulerSmoothPressureRepresentative EulerClassicalDivergence EulerSobolevPointEvaluation
  EulerSobolevJointEvaluation
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The actual common continuous L² path, defined from the base finite correction. -/
def FiniteFamily.commonPath (F : FiniteFamily period hT A) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  (valueOperator period 7).compLeftContinuous ℝ (Icc (0 : ℝ) T) (F.solution 6 le_rfl)

/-- Every supplied finite correction realizes the common actual L² path. -/
theorem FiniteFamily.value_common (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.solution q hq t) = F.commonPath period t :=
  F.value_base period C q hq t

/-- The common correction has zero initial trace. -/
theorem FiniteFamily.commonPath_initial (F : FiniteFamily period hT A) :
    F.commonPath period ⟨0, le_rfl, hT.le⟩ = 0 := by
  change value period (F.solution 6 le_rfl ⟨0, le_rfl, hT.le⟩) = 0
  rw [F.initial]
  rfl

/-- The common correction satisfies the actual closed lifted divergence constraint. -/
theorem FiniteFamily.commonPath_divergence (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    F.commonPath period t ∈ divergenceFreeSpace period A.κ A.direction :=
  F.divergence 6 le_rfl t

/-- The common correction has an actual strong spatial jet at every derivative order. -/
def FiniteFamily.commonJet (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (n : ℕ) (t : Icc (0 : ℝ) T) : SpatialJet period standardDirection n (F.commonPath period t) := by
  rw [← F.value_common period C (n+6) (by omega) t]
  exact EulerH6Pressure.SpatialJet.restrict
    (toJet period (F.solution (n+6) (by omega) t)) n (by omega)

/-- The common L² path satisfies the actual nonlinear inviscid equation. -/
theorem FiniteFamily.commonPath_hasDerivAt (F : FiniteFamily period hT A)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le (F.commonPath period))
      (value period (((A.atOrder period 6).coefficients period le_rfl).apply
        ⟨t, ht.1.le, ht.2.le⟩ (F.solution 6 le_rfl ⟨t, ht.1.le, ht.2.le⟩))) t :=
  F.equation 6 le_rfl t ht

/-- Every other genuine finite-order correction realizes this same common field.
Consequently bounds proved for any particular finite solver may be transferred to the assembled solution. -/
theorem FiniteFamily.realizes_common (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hi : u ⟨0, le_rfl, hT.le⟩ = 0)
    (hd : ∀ t, value period (u t) ∈ divergenceFreeSpace period A.κ A.direction)
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT.le u r))
        (value period (((A.atOrder period q).coefficients period hq).apply
          ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))) t)
    (t : Icc (0 : ℝ) T) : value period (u t) = F.commonPath period t := by
  rw [F.unique_at_order period C q hq u hi hd hu]
  exact F.value_common period C q hq t

/-- Bounded H3 evaluation fixes a canonical actual pointwise representative of the common correction. -/
def FiniteFamily.pointField (F : FiniteFamily period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : Vector3 :=
  pointEvaluation period x (restrictOperator period (by omega : 3 ≤ 7) (F.solution 6 le_rfl t))

/-- The canonical common field is an actual representative of its L² path. -/
theorem FiniteFamily.pointField_ae (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    (F.commonPath period t : LiftDomain period → Vector3) =ᵐ[liftMeasure period] F.pointField period t :=
  representative_ae period (restrictOperator period (by omega : 3 ≤ 7) (F.solution 6 le_rfl t))

/-- The canonical common field is jointly continuous in time and the cylinder point. -/
theorem FiniteFamily.pointField_joint_continuous (F : FiniteFamily period hT A) :
    Continuous (F.pointField period).uncurry :=
  path_representative_joint_continuous period
    ((restrictOperator period (by omega : 3 ≤ 7)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (F.solution 6 le_rfl))

/-- Proved compatibility and all finite genuine jets make the canonical common field spatially smooth. -/
theorem FiniteFamily.pointField_smooth (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (F.pointField period t) x) := by
  obtain ⟨g, hg, ha⟩ := exists_smooth_representative period (F.commonPath period t)
    (fun n => F.commonJet period C n t)
  have he : F.pointField period t = g :=
    representative_eq period _ g (smoothField_continuous period g hg) ha
  rw [he]
  exact hg x

/-- The canonical smooth field has pointwise zero lifted divergence. -/
theorem FiniteFamily.pointField_divergence (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    (∑ i : Fin 3, (fieldDerivative period (coordinateDirection A.κ A.direction i)
      (F.pointField period t) x) i) = 0 :=
  divergenceFree_classical_divergence_zero period A.κ A.direction (F.commonPath period t)
    (F.commonPath_divergence period t) (F.pointField period t) (F.pointField_ae period t)
    (F.pointField_smooth period C t) x

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! Coherence and all-order regularity of the actual pressure associated with a finite correction family. -/

noncomputable section

namespace EulerCorrectionAssembly

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerCorrectionLowerData
  EulerCorrectionSourceRestriction EulerAllOrderCorrectionData EulerSobolevCoefficientPressure
  EulerVolterraConvolution

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The actual continuous nonlinear raw source of each finite correction. -/
def FiniteFamily.rawSourcePath (F : FiniteFamily period hT A) (q : ℕ) (hq : 6 ≤ q) :
    C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  rawPath period hq (A.atOrder period q) (F.solution q hq)

/-- The actual signed coercive pressure of each finite correction. -/
def FiniteFamily.signedPressurePath (F : FiniteFamily period hT A) (q : ℕ) (hq : 6 ≤ q) :
    C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  pressurePath period hq (A.atOrder period q) (F.solution q hq)

/-- Proved correction compatibility gives exact restriction of the actual nonlinear sources. -/
theorem FiniteFamily.rawSourcePath_truncate (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    truncateOperator period q (F.rawSourcePath period (q+1) (hq.trans (Nat.le_succ q)) t) =
      F.rawSourcePath period q hq t := by
  have h := truncate_rawSource period hq (A.atOrder period (q+1))
    (A.metric.jet q) (A.linear.jet q) (fun i => (A.quadratic i).jet q)
    (A.metric.continuous q) (A.linear.continuous q) (fun i => (A.quadratic i).continuous q)
    t (F.solution (q+1) (hq.trans (Nat.le_succ q)) t)
  rw [A.lower_atOrder period q] at h
  have he := congrArg (fun f => f t) (F.compatible period C q hq)
  change truncateOperator period (q+1) (F.solution (q+1) (hq.trans (Nat.le_succ q)) t) =
    F.solution q hq t at he
  rw [he] at h
  exact h

/-- Adjacent nonlinear source realizations have the same actual L² value. -/
theorem FiniteFamily.rawSourcePath_value_succ (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.rawSourcePath period (q+1) (hq.trans (Nat.le_succ q)) t) =
      value period (F.rawSourcePath period q hq t) :=
  congrArg (value period (q := q)) (F.rawSourcePath_truncate period C q hq t)

/-- The genuine signed coercive pressures agree at adjacent Sobolev orders. -/
theorem FiniteFamily.signedPressurePath_value_succ (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.signedPressurePath period (q+1) (hq.trans (Nat.le_succ q)) t) =
      value period (F.signedPressurePath period q hq t) := by
  change -value period (pressureSobolevOperator period (A.metric.jet (q+1) t) A.κ A.direction
    A.coercivity A.coercivity_pos (A.metric_pos t)
    (F.rawSourcePath period (q+1) (hq.trans (Nat.le_succ q)) t)) =
      -value period (pressureSobolevOperator period (A.metric.jet q t) A.κ A.direction
        A.coercivity A.coercivity_pos (A.metric_pos t) (F.rawSourcePath period q hq t))
  rw [pressureSobolevOperator_value, pressureSobolevOperator_value, F.rawSourcePath_value_succ period C]

/-- Every finite signed pressure is a realization of the same actual base pressure. -/
theorem FiniteFamily.signedPressurePath_value_base (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.signedPressurePath period q hq t) =
      value period (F.signedPressurePath period 6 le_rfl t) := by
  exact Nat.le_induction (P := fun n hn => value period (F.signedPressurePath period n hn t) =
      value period (F.signedPressurePath period 6 le_rfl t)) rfl
    (fun n hn ih => (F.signedPressurePath_value_succ period C n hn t).trans ih) q hq

/-- The actual common signed correction pressure is a continuous L² path. -/
def FiniteFamily.commonPressure (F : FiniteFamily period hT A) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  (valueOperator period 6).compLeftContinuous ℝ (Icc (0 : ℝ) T) (F.signedPressurePath period 6 le_rfl)

/-- Each finite pressure realizes the common actual signed pressure field. -/
theorem FiniteFamily.signedPressurePath_value_common (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.signedPressurePath period q hq t) = F.commonPressure period t :=
  F.signedPressurePath_value_base period C q hq t

/-- The actual common pressure lies in the closed lifted gradient space. -/
theorem FiniteFamily.commonPressure_gradient (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    F.commonPressure period t ∈ gradientSpace period A.κ A.direction :=
  (A.atOrder period 6).pressure_mem_gradient period le_rfl t (F.solution 6 le_rfl t)

/-- The actual common pressure has genuine strong spatial jets of every order. -/
def FiniteFamily.pressureJet (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (n : ℕ) (t : Icc (0 : ℝ) T) : SpatialJet period standardDirection n (F.commonPressure period t) := by
  rw [← F.signedPressurePath_value_common period C (n+6) (by omega) t]
  exact EulerH6Pressure.SpatialJet.restrict
    (toJet period (F.signedPressurePath period (n+6) (by omega) t)) n (by omega)

/-- The common correction satisfies the literal equation with its reconstructed actual signed pressure. -/
theorem FiniteFamily.commonPath_pressure_equation (F : FiniteFamily period hT A)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT.le (F.commonPath period))
      (-value period (F.rawSourcePath period 6 le_rfl ⟨t, ht.1.le, ht.2.le⟩) -
        (A.metric.coefficient ⟨t, ht.1.le, ht.2.le⟩).operator
          (F.commonPressure period ⟨t, ht.1.le, ht.2.le⟩)) t := by
  have h := F.commonPath_hasDerivAt period t ht
  rw [(A.atOrder period 6).source_value period le_rfl] at h
  exact h

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine continuous Sobolev realizations of the assembled correction and its actual pressure at every order. -/

noncomputable section

namespace EulerCorrectionAssembly

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAllOrderCorrectionData

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The assembled correction as one actual L² field with continuous Sobolev realizations at every order. -/
def FiniteFamily.fieldTower (F : FiniteFamily period hT A) (C : ComparisonData period hT A) :
    FieldTower period T where
  field := F.commonPath period
  realization q := (restrictOperator period (by omega : q ≤ (q+6)+1)).compLeftContinuous ℝ
    (Icc (0 : ℝ) T) (F.solution (q+6) (by omega))
  value_eq q t := F.value_common period C (q+6) (by omega) t

/-- The actual signed pressure as one L² field with continuous Sobolev realizations at every order. -/
def FiniteFamily.pressureTower (F : FiniteFamily period hT A) (C : ComparisonData period hT A) :
    FieldTower period T where
  field := F.commonPressure period
  realization q := (restrictOperator period (by omega : q ≤ q+6)).compLeftContinuous ℝ
    (Icc (0 : ℝ) T) (F.signedPressurePath period (q+6) (by omega))
  value_eq q t := F.signedPressurePath_value_common period C (q+6) (by omega) t

/-- Each finite solution is exactly the common tower's realization at that same Sobolev order. -/
theorem FiniteFamily.solution_eq_realization (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) :
    F.solution q hq = (F.fieldTower period C).realization (q+1) := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  exact (F.value_common period C q hq t).trans
    ((F.fieldTower period C).value_eq (q+1) t).symm

/-- Every finite signed pressure is exactly the common pressure tower's realization at that order. -/
theorem FiniteFamily.signedPressurePath_eq_realization (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) :
    F.signedPressurePath period q hq = (F.pressureTower period C).realization q := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  exact (F.signedPressurePath_value_common period C q hq t).trans
    ((F.pressureTower period C).value_eq q t).symm

end EulerCorrectionAssembly
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine smooth scalar graph pressure obtained from the closed lifted L² gradient space. -/

noncomputable section

namespace EulerGraphPressurePotential

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerClassicalPressureCurl EulerGraphPullback
  EulerSpatialSobolevInverse EulerPressureSpatialRegularity EulerSmoothPressureRepresentative
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The oscillating physical graph in the actual periodic cylinder. -/
def cylinderGraph (k : ℝ) (m : Vector3) (x : Vector3) : LiftDomain period :=
  (x, (k * ⟪m, x⟫_ℝ : ℝ))

omit [Fact (0 < period)] in
/-- Coordinate lifted symmetry implies symmetry on arbitrary spatial vectors. -/
theorem lifted_symmetry_of_coordinates (κ : ℝ) (m : Vector3)
    (L : LiftTangent →L[ℝ] Vector3)
    (hL : ∀ i j, (L (coordinateDirection κ m i)) j = (L (coordinateDirection κ m j)) i)
    (a b : Vector3) :
    ⟪L (transportDirection κ m a), b⟫_ℝ = ⟪L (transportDirection κ m b), a⟫_ℝ := by
  rw [← coordinateDirections_sum κ m a, ← coordinateDirections_sum κ m b, map_sum, map_sum]
  simp only [map_smul, sum_inner, real_inner_smul_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Pi.star_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hL i j]
  ring

/-- A smooth representative of a lifted L² gradient has a genuine smooth scalar pressure on every physical graph. -/
theorem gradientSpace_has_graph_potential (κ k : ℝ) (hκ : k * κ = 1) (m : Vector3)
    (p : LiftL2 period) (hp : p ∈ gradientSpace period κ m)
    (g : LiftDomain period → Vector3)
    (hrep : (p : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∃ q : Vector3 → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, gradient q x = κ • g (cylinderGraph period k m x) := by
  let P : LiftTangent → Vector3 := localFieldLift period g 0
  have hclosed : ∀ z a b,
      ⟪fderiv ℝ P z (liftedDirection κ m a), b⟫_ℝ =
        ⟪fderiv ℝ P z (liftedDirection κ m b), a⟫_ℝ := by
    intro z a b
    have hcurl := gradientSpace_classical_curl_zero period κ m p hp g hrep hg (coveringMap period z)
    have hder : fderiv ℝ P z = fderiv ℝ (localFieldLift period g (coveringMap period z)) 0 :=
      (fderiv_localFieldLift_cover period g z).symm
    rw [hder]
    exact lifted_symmetry_of_coordinates κ m _ hcurl a b
  obtain ⟨q, hqs, hq⟩ := lifted_closed_field_has_graph_potential P (hg 0) k κ hκ m hclosed
  refine ⟨q, hqs, fun x => ?_⟩
  simpa only [P, localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add,
    graphMap_apply, cylinderGraph] using hq x

/-- All-order coefficient and forcing jets yield an actual smooth scalar potential for the coercive graph pressure. -/
theorem coercive_pressure_has_graph_potential (A : SmoothCoefficient period) (f : LiftL2 period)
    (K : ∀ s : ℕ, CoefficientJet period EulerCylinderSobolev.standardDirection s A)
    (J : ∀ s : ℕ, SpatialJet period EulerCylinderSobolev.standardDirection s f)
    (κ k : ℝ) (hκ : k * κ = 1) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    ∃ (g : LiftDomain period → Vector3) (q : Vector3 → ℝ),
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) ∧
      (A.pressure κ m c hc hpos f : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g ∧
      ContDiff ℝ ∞ q ∧ ∀ x, gradient q x = κ • g (cylinderGraph period k m x) := by
  obtain ⟨g, hgs, hrep⟩ := exists_smooth_pressure period A f K J κ m c hc hpos
  have hp : A.pressure κ m c hc hpos f ∈ gradientSpace period κ m :=
    liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos f
  obtain ⟨q, hqs, hq⟩ := gradientSpace_has_graph_potential period κ k hκ m
    (A.pressure κ m c hc hpos f) hp g hrep hgs
  exact ⟨g, q, hgs, hrep, hqs, hq⟩

end EulerGraphPressurePotential
end
end EulerChunkUnit

section EulerChunkUnit

/-! Radial reconstruction of a canonically normalized scalar potential. -/

noncomputable section

namespace EulerCanonicalGraphPotential

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace
open scoped ContDiff

/-- The scalar radial integral of a spatial vector field, based at the origin. -/
def radialPotential (V : Vector3 → Vector3) (x : Vector3) : ℝ :=
  ∫ s in (0 : ℝ)..1, ⟪V (s • x), x⟫_ℝ

/-- The radial integral is normalized to vanish at the origin. -/
theorem radialPotential_zero (V : Vector3 → Vector3) : radialPotential V 0 = 0 := by
  simp [radialPotential]

/-- The fundamental theorem of calculus identifies the radial integral with a normalized genuine potential. -/
theorem radialPotential_eq_sub (V : Vector3 → Vector3) (hV : Continuous V)
    (q : Vector3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, gradient q x = V x)
    (x : Vector3) : radialPotential V x = q x - q 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => q (r • x)) ⟪V (s • x), x⟫_ℝ s := by
    have h := ((hq.differentiable (by simp)) (s • x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const x)
    simpa only [Function.comp_def, id_eq, one_smul, ← inner_gradient_left, hgrad] using h
  have hi : IntervalIntegrable (fun s : ℝ => ⟪V (s • x), x⟫_ℝ) volume 0 1 :=
    ((hV.comp (continuous_id.smul continuous_const)).inner continuous_const).intervalIntegrable 0 1
  simpa only [radialPotential, one_smul, zero_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi

/-- A radial reconstruction of a genuine smooth gradient is itself spatially smooth. -/
theorem radialPotential_smooth (V : Vector3 → Vector3) (hV : Continuous V)
    (q : Vector3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, gradient q x = V x) :
    ContDiff ℝ ∞ (radialPotential V) := by
  have he : radialPotential V = fun x => q x - q 0 :=
    funext (radialPotential_eq_sub V hV q hq hgrad)
  rw [he]
  exact hq.sub contDiff_const

/-- Radial normalization preserves the actual gradient. -/
theorem radialPotential_gradient (V : Vector3 → Vector3) (hV : Continuous V)
    (q : Vector3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, gradient q x = V x)
    (x : Vector3) : gradient (radialPotential V) x = V x := by
  have he : radialPotential V = fun x => q x - q 0 :=
    funext (radialPotential_eq_sub V hV q hq hgrad)
  rw [he, gradient, fderiv_sub_const]
  exact hgrad x

/-- A jointly continuous vector field has a jointly continuous radial scalar potential. -/
theorem radialPotential_joint_continuous {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] [LocallyCompactSpace T]
    (V : T → Vector3 → Vector3) (hV : Continuous V.uncurry) :
    Continuous (fun p : T × Vector3 => radialPotential (V p.1) p.2) := by
  have hc : Continuous (fun p : (T × Vector3) × ℝ =>
      ⟪V p.1.1 (p.2 • p.1.2), p.1.2⟫_ℝ) := by
    exact (hV.comp ((continuous_fst.fst).prodMk
      (continuous_snd.smul continuous_fst.snd))).inner continuous_fst.snd
  have hi := continuous_parametric_integral_of_continuous
    (μ := volume)
    (f := fun p : T × Vector3 => fun s : ℝ => ⟪V p.1 (s • p.2), p.2⟫_ℝ)
    hc (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  simpa only [radialPotential, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using hi

end EulerCanonicalGraphPotential
end
end EulerChunkUnit


