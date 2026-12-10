-- Prove2me | Definitions.hex_bc.hex_28.Def_EulerChunk3641_006
-- name    : EulerChunk3641_006
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T03:28:54.43854+00:00
-- url     : https://prove2.me/theorems/bc28692c-49c7-5677-9d9f-9a6ef6583e22
-- title:
--   Euler blowup chunk 6 (#3641)
-- statement:
--   Chunk 6 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_23.hex_26.Def_EulerChunk3641_005
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.Pi

section EulerChunkUnit

/-! Genuine Sobolev derivative words and time fields are independent of harmless order reindexing. -/

noncomputable section

namespace EulerSobolevWordValueIdentity

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerMildTopWord
  EulerTimeLp EulerVolterraConvolution EulerRegularizedTopBlocks EulerSobolevMaximalRegularity

variable (period : ℝ) [Fact (0 < period)]

/-- Equal actual L² fields have identical strong derivative words at every shared Sobolev order. -/
theorem word_of_value_eq {p q n : ℕ} (u : SobolevSpace period p) (v : SobolevSpace period q)
    (huv : value period u = value period v) (hp : n ≤ p) (hq : n ≤ q) (w : Fin n → Fin 4) :
    word period u hp w = word period v hq w := by
  rw [← toJet_word period u hp w, ← toJet_word period v hq w]
  exact EulerPressureJetIdentities.SpatialJet.word_unique _ _ huv hp hq w

/-- Every actual bounded derivative block depends only on its underlying field when the required derivatives exist. -/
theorem boundedWordBlock_of_value_eq {p q r n : ℕ} (u : SobolevSpace period p) (v : SobolevSpace period q)
    (huv : value period u = value period v) (hp : r+n ≤ p) (hq : r+n ≤ q) (w : Fin n → Fin 4) :
    boundedWordBlock period r n hp w u = boundedWordBlock period r n hq w v := by
  apply value_injective period
  rw [boundedWordBlock_value, boundedWordBlock_value]
  exact word_of_value_eq period u v huv (by omega) (by omega) w

/-- The genuine maximal-regularity time field reindexed from H^(2+q) to H^((q+1)+1). -/
def reindexMaximalTime (q : ℕ) (T : ℝ) (U : TimeLp T (SobolevSpace period (2+q))) :
    TimeLp T (SobolevSpace period ((q+1)+1)) :=
  (restrictOperator period (by omega : (q+1)+1 ≤ 2+q)).compLpL 2 (timeMeasure T) U

/-- This actual reindexing preserves the represented L² field almost everywhere in time. -/
theorem reindexMaximalTime_value (q : ℕ) (T : ℝ) (U : TimeLp T (SobolevSpace period (2+q))) :
    (fun t => value period (reindexMaximalTime period q T U t)) =ᵐ[timeMeasure T]
      fun t => value period (U t) := by
  filter_upwards [(restrictOperator period (by omega : (q+1)+1 ≤ 2+q)).coeFn_compLpL U] with t ht
  exact congrArg (value period) ht

/-- The reindexed genuine maximal-regularity field restricts to the original continuous solution. -/
theorem reindexMaximalTime_restriction {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (nhds U)) :
    (fun t => truncateOperator period (q+1) (reindexMaximalTime period q T U t)) =ᵐ[timeMeasure T]
      extendPath T hT u := by
  filter_upwards [reindexMaximalTime_value period q T U,
    maximal_limit_restriction period T hT u U hU] with t hv hu
  apply value_injective period
  exact hv.trans (congrArg (value period) hu)

end EulerSobolevWordValueIdentity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact energy forcing from the literal raw, projected, and signed-pressure field identities. -/

noncomputable section

namespace EulerProjectedForcingFields

open InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevTransport EulerMildTopWord
  EulerEnergyWordCoordinates EulerSobolevWordValueIdentity EulerProjectedEnergyForcing
  EulerGevreyCorrectionForcing EulerGevreyMetricComparison EulerBaseWordMetric EulerSobolevMetricTransport

variable (period : ℝ) [Fact (0 < period)]

/-- Actual raw-source and pressure identities determine the complete differentiated forcing, independently of the chosen equivalent higher representative. -/
theorem forcing_word_of_actual_fields {s r : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (K0 : CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (hL : ∀ i, ‖velocityComponents κ m i‖ ≤ 1)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s+1)) (V : SobolevSpace period r)
    (hzu : value period z = value period u) (hV : value period V = value period v)
    (f raw F P : SobolevSpace period s)
    (hraw : raw = transportBilinear period hs (velocityComponents κ m) hL u v+f)
    (hF : F = -(projectedSourceOperator period K κ m c hc hpos raw))
    (hP : P = -(pressureSobolevOperator period K κ m c hc hpos raw))
    (I : ExternalWord N) (a : BaseWord 6) (horder : 1+energyLength I a ≤ r) :
    word period F (energyLength_le hN I a) (energyWord I a) +
      transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) horder (energyWord I a) V) +
      A.operator (word period P (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f)
        (pressureSobolevOperator period K κ m c hc hpos
          (transportBilinear period hs (velocityComponents κ m) hL u v)) I a := by
  let D := wordOperator period (⟨⟨energyLength I a,Nat.lt_succ_of_le (energyLength_le hN I a)⟩,energyWord I a⟩ : SobolevWord s)
  let Tr := transportOperator period (by omega : 3 ≤ s) κ m z
  have hf' := hF.trans (congrArg (fun x : SobolevSpace period s => -(projectedSourceOperator period K κ m c hc hpos x)) hraw)
  have hp' := hP.trans (congrArg (fun x : SobolevSpace period s => -(pressureSobolevOperator period K κ m c hc hpos x)) hraw)
  have hblock := boundedWordBlock_of_value_eq period V v hV horder
    (by have := energyLength_le hN I a; omega : 1+energyLength I a ≤ s+1) (energyWord I a)
  have he := congrArg₂ (fun x y : SobolevSpace period s => D x+
    Tr (boundedWordBlock period 1 (energyLength I a) horder (energyWord I a) V)+A.operator (D y)) hf' hp'
  have ht := congrArg (fun b : SobolevSpace period 1 =>
    D (-(projectedSourceOperator period K κ m c hc hpos
      (transportBilinear period hs (velocityComponents κ m) hL u v+f)))+Tr b+
    A.operator (D (-(pressureSobolevOperator period K κ m c hc hpos
      (transportBilinear period hs (velocityComponents κ m) hL u v+f))))) hblock
  exact he.trans (ht.trans (projected_forcing_word period hs K K0 N hN κ m c hc hpos hL z u v hzu f I a))

end EulerProjectedForcingFields
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual representatives of linear source, transport, and pressure combinations in Bochner time spaces. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set EulerVolterraConvolution

variable {E V W H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A genuine sum of fixed spatial and time-dependent operator actions has its literal pointwise representative. -/
theorem timeLinearForcing_ae (T : ℝ) (hT : 0 ≤ T) (D : E →L[ℝ] H) (B : V →L[ℝ] W)
    (A : C(Icc (0 : ℝ) T, W →L[ℝ] H)) (G : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (U : TimeLp T V) (F P : TimeLp T E) :
    (((D.compLpL 2 (timeMeasure T) F + timeMultiplier T hT A (B.compLpL 2 (timeMeasure T) U) +
      timeMultiplier T hT G (D.compLpL 2 (timeMeasure T) P)) : TimeLp T H) : ℝ → H) =ᵐ[timeMeasure T]
      fun t => D (F t) + A (projIcc 0 T hT t) (B (U t)) + G (projIcc 0 T hT t) (D (P t)) := by
  let DF := D.compLpL 2 (timeMeasure T) F
  let BU := B.compLpL 2 (timeMeasure T) U
  let DP := D.compLpL 2 (timeMeasure T) P
  let AB := timeMultiplier T hT A BU
  let GP := timeMultiplier T hT G DP
  filter_upwards [Lp.coeFn_add (DF+AB) GP, Lp.coeFn_add DF AB,
    D.coeFn_compLpL F, B.coeFn_compLpL U, D.coeFn_compLpL P,
    timeMultiplier_ae T hT A BU, timeMultiplier_ae T hT G DP] with t h1 h2 h3 h4 h5 h6 h7
  change (DF+AB+GP) t = _
  simp only [Pi.add_apply] at h1 h2
  rw [h1,h2,h3,h6,h7,h4,h5]
  rfl

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal almost-everywhere representatives of the limiting actual word forcing. -/

noncomputable section

namespace EulerRegularizedForcingRepresentative

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerMildTopWord
  EulerRegularizedForcingWord EulerRegularizedEnergyFamily EulerTimeFamily EulerTimeLp
  EulerVolterraConvolution EulerWeightedForcingTime EulerFiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The limiting word forcing has exactly the differentiated-source plus transport plus pressure representative. -/
theorem forcingWordTime_ae {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4) (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1))) :
    (forcingWordTime period hm w T hT A G U F P : ℝ → LiftL2 period) =ᵐ[timeMeasure T]
      fun t => word period (F t) hm w + A (projIcc 0 T hT t)
        (boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w (U t)) +
        G (projIcc 0 T hT t) (word period (P t) hm w) := by
  exact timeLinearForcing_ae T hT
    (wordOperator period (⟨⟨m,Nat.lt_succ_of_le hm⟩,w⟩ : SobolevWord (q+1)))
    (boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w) A G U F P

/-- The limiting finite family has its literal actual word forcing at every component almost everywhere. -/
theorem forcingFamilyTime_ae {α β : Type*} [Fintype β] {q : ℕ}
    (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4) (hd : ∀ i j, d i j ≤ q+1)
    (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1))) (i : α) :
    (forcingFamilyTime period d w hd T hT A G U F P i : ℝ → β → LiftL2 period) =ᵐ[timeMeasure T]
      fun t j => word period (F t) (hd i j) (w i j) + A (projIcc 0 T hT t)
        (boundedWordBlock period 1 (d i j) (by have := hd i j; omega : 1+d i j ≤ 2+q) (w i j) (U t)) +
        G (projIcc 0 T hT t) (word period (P t) (hd i j) (w i j)) := by
  filter_upwards [familyTime_ae T (fun j => forcingWordTime period (hd i j) (w i j) T hT A G U F P),
    ae_all_iff.mpr (fun j => forcingWordTime_ae period (hd i j) (w i j) T hT A G U F P)] with t h1 h2
  change familyTime T _ t = _
  rw [h1]
  exact funext h2

/-- The limiting weighted forcing is the genuine finite sum of norms of the literal differentiated PDE forcing. -/
theorem weighted_forcing_ae {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}
    (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4) (hd : ∀ i j, d i j ≤ q+1)
    (T : ℝ) (hT : 0 ≤ T) (weights : α → C(Icc (0 : ℝ) T, ℝ))
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1))) :
    (weightedForcingTime T hT weights (forcingFamilyTime period d w hd T hT A G U F P) : ℝ → ℝ) =ᵐ[timeMeasure T]
      fun t => ∑ i, extendPath T hT (weights i) t * familyNorm (fun j =>
        word period (F t) (hd i j) (w i j) + A (projIcc 0 T hT t)
          (boundedWordBlock period 1 (d i j) (by have := hd i j; omega : 1+d i j ≤ 2+q) (w i j) (U t)) +
          G (projIcc 0 T hT t) (word period (P t) (hd i j) (w i j))) := by
  filter_upwards [weightedForcingTime_ae T hT weights (forcingFamilyTime period d w hd T hT A G U F P),
    ae_all_iff.mpr (fun i => forcingFamilyTime_ae period d w hd T hT A G U F P i)] with t h1 h2
  rw [h1]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun v : β → LiftL2 period =>
    extendPath T hT (weights i) t * familyNorm v) (h2 i))

end EulerRegularizedForcingRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact restriction and time continuity of the actual order-zero correction source. -/

noncomputable section

namespace EulerSobolevCorrectionCompatibility

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevNonlinearCompatibility
  EulerSobolevL2Product EulerGevreyOrderZero EulerAsymmetricTransport EulerVectorCylinder
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance correctionCompatGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance correctionCompatSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual derivative-free Euler term restricts to the same lower-order field. -/
theorem restrict_algebraicAt {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hqp : q ≤ p)
    (A : Fin 3 → SmoothCoefficient period)
    (KP : ∀ i, CoefficientJet period standardDirection p (A i))
    (KQ : ∀ i, CoefficientJet period standardDirection q (A i)) (u v : SobolevSpace period p) :
    restrictOperator period hqp (algebraicAt period hp (fun i => coefficientSobolevOperator period (KP i)) u v) =
      algebraicAt period hq (fun i => coefficientSobolevOperator period (KQ i))
        (restrictOperator period hqp u) (restrictOperator period hqp v) := by
  simp only [algebraicAt, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [restrict_coefficient period hqp (KP i) (KQ i),
    restrict_productHq period hp hq hqp (coordinate 3 i) (coordinate_norm_le 3 i)]

/-- Background transport has precisely the same value on every compatible Sobolev level. -/
theorem restrict_backgroundDrift {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hqp : q ≤ p)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (z : SobolevSpace period (p+1)) (e : SobolevSpace period p) :
    restrictOperator period hqp (backgroundDrift period hp L hL z e) =
      backgroundDrift period hq L hL (restrictOperator period (Nat.succ_le_succ hqp) z) (restrictOperator period hqp e) := by
  exact restrict_asymmetricTransport period hp hq hqp L hL e z

/-- The full actual order-zero source agrees exactly with its lower-order construction. -/
theorem restrict_orderZeroSource {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hqp : q ≤ p)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (A0 : SmoothCoefficient period) (KP0 : CoefficientJet period standardDirection p A0)
    (KQ0 : CoefficientJet period standardDirection q A0) (A : Fin 3 → SmoothCoefficient period)
    (KP : ∀ i, CoefficientJet period standardDirection p (A i))
    (KQ : ∀ i, CoefficientJet period standardDirection q (A i))
    (z : SobolevSpace period (p+1)) (r e : SobolevSpace period p) :
    restrictOperator period hqp (orderZeroSource period hp L hL (coefficientSobolevOperator period KP0)
      (fun i => coefficientSobolevOperator period (KP i)) z r e) =
      orderZeroSource period hq L hL (coefficientSobolevOperator period KQ0)
        (fun i => coefficientSobolevOperator period (KQ i))
        (restrictOperator period (Nat.succ_le_succ hqp) z) (restrictOperator period hqp r) (restrictOperator period hqp e) := by
  simp only [orderZeroSource, map_add, restrict_backgroundDrift period hp hq hqp L hL,
    restrict_coefficient period hqp KP0 KQ0, restrict_algebraicAt period hp hq hqp A KP KQ,
    restrictOperator_truncate, truncate_restrictOperator]

/-- A continuous coefficient and two continuous energy-order paths give a continuous actual algebraic term. -/
theorem algebraicAt_continuous {s : ℕ} (hs : 6 ≤ s) {T : Type*} [TopologicalSpace T]
    (C : T → Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (hC : ∀ i, Continuous (fun t => C t i)) (u v : T → SobolevSpace period s)
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => algebraicAt period hs (C t) (u t) (v t)) := by
  apply continuous_finsetSum
  intro i _
  exact (hC i).clm_apply (((productHqBilinear period hs (coordinate 3 i) (coordinate_norm_le 3 i)).continuous.comp hu).clm_apply hv)

/-- The actual order-zero source is continuous at the energy Sobolev level, without an additional error derivative. -/
theorem orderZeroSource_continuous {s : ℕ} (hs : 6 ≤ s) {T : Type*} [TopologicalSpace T]
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : T → SobolevSpace period s →L[ℝ] SobolevSpace period s) (hC0 : Continuous C0)
    (C : T → Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (hC : ∀ i, Continuous (fun t => C t i))
    (z : T → SobolevSpace period (s+1)) (r e : T → SobolevSpace period s)
    (hz : Continuous z) (hr : Continuous r) (he : Continuous e) :
    Continuous (fun t => orderZeroSource period hs L hL (C0 t) (C t) (z t) (r t) (e t)) := by
  have hd : Continuous (fun t => backgroundDrift period hs L hL (z t) (e t)) :=
    ((asymmetricTransport period hs L hL).continuous.comp he).clm_apply hz
  have hzt := (truncateOperator period s).continuous.comp hz
  exact ((((hr.add hd).add (hC0.clm_apply he)).add
    (algebraicAt_continuous period hs C hC _ e hzt he)).add
    (algebraicAt_continuous period hs C hC e _ he hzt)).add
    (algebraicAt_continuous period hs C hC e e he he)

end EulerSobolevCorrectionCompatibility
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong actual heat approximation and time-dependent operator commutators in Bochner Sobolev spaces. -/

noncomputable section

namespace EulerSobolevTimeRegularization

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerHeatRegularizedPaths EulerTimeLp
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine Sobolev heat regularizations converge strongly on every Bochner L² time field. -/
theorem heat_timeLp_tendsto (q : ℕ) (T : ℝ) (u : TimeLp T (SobolevSpace period q)) :
    Filter.Tendsto (fun n => (heatOperator period q (regularizerVariance n)).compLpL 2 (timeMeasure T) u)
      Filter.atTop (𝓝 u) := by
  apply strong_operator_timeLp_tendsto T (fun n => heatOperator period q (regularizerVariance n)) 1
  · intro n x
    simpa only [one_mul] using heatOperator_bound period (regularizerVariance n) x
  · intro x
    have h := (heatOperator_continuous period x).continuousAt.tendsto.comp regularizerVariance_tendsto
    simpa only [heatOperator_zero, Function.comp_def] using h

/-- Actual heat approximation commutes asymptotically with every continuous bounded time-dependent Sobolev operator. -/
theorem heat_time_commutator_tendsto (p q : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period q →L[ℝ] SobolevSpace period p))
    (u : TimeLp T (SobolevSpace period q)) :
    Filter.Tendsto (fun n =>
      timeMultiplier T hT A ((heatOperator period q (regularizerVariance n)).compLpL 2 (timeMeasure T) u) -
        (heatOperator period p (regularizerVariance n)).compLpL 2 (timeMeasure T) (timeMultiplier T hT A u))
      Filter.atTop (𝓝 0) := by
  have hA := (timeMultiplier T hT A).continuous.continuousAt.tendsto.comp (heat_timeLp_tendsto period q T u)
  have hB := heat_timeLp_tendsto period p T (timeMultiplier T hT A u)
  simpa only [sub_self, Function.comp_def] using hA.sub hB

/-- The actual heat commutator vanishes in the full L² time norm. -/
theorem heat_time_commutator_norm_tendsto (p q : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period q →L[ℝ] SobolevSpace period p))
    (u : TimeLp T (SobolevSpace period q)) :
    Filter.Tendsto (fun n => ‖
      timeMultiplier T hT A ((heatOperator period q (regularizerVariance n)).compLpL 2 (timeMeasure T) u) -
        (heatOperator period p (regularizerVariance n)).compLpL 2 (timeMeasure T) (timeMultiplier T hT A u)‖)
      Filter.atTop (𝓝 (0 : ℝ)) := by
  simpa only [norm_zero] using (heat_time_commutator_tendsto period p q T hT A u).norm

end EulerSobolevTimeRegularization
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual derivative-losing transport on continuous coefficients and square-integrable higher Sobolev states. -/

noncomputable section

namespace EulerTimeSobolevTransport

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAsymmetricTransport
  EulerTimeLp EulerVolterraConvolution EulerSobolevTimeRegularization EulerHeatRegularizedPaths
  EulerSobolevHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A named local normed-group instance for the actual Sobolev scale. -/
local instance transportTimeGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- A named local real normed-space instance for the actual Sobolev scale. -/
local instance transportTimeSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- A continuous actual velocity path gives a continuous path of asymmetric transport operators. -/
def transportPath {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s)) :
    C(Icc (0 : ℝ) T, SobolevSpace period (s+1) →L[ℝ] SobolevSpace period s) :=
  (asymmetricTransport period hs L hL).compLeftContinuous ℝ (Icc (0 : ℝ) T) u

/-- Actual nonlinear transport of a higher Sobolev time field belongs to the full energy-order Bochner space. -/
def transportTime {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (v : TimeLp T (SobolevSpace period (s+1))) : TimeLp T (SobolevSpace period s) :=
  timeMultiplier T hT (transportPath period hs L hL T u) v

/-- The actual Bochner transport is literal asymmetric Sobolev transport almost everywhere in time. -/
theorem transportTime_ae {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (v : TimeLp T (SobolevSpace period (s+1))) :
    (transportTime period hs L hL T hT u v : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t => asymmetricTransport period hs L hL (extendPath T hT u t) (v t) :=
  timeMultiplier_ae T hT (transportPath period hs L hL T u) v

/-- Genuine heat smoothing and actual transport commute asymptotically in the energy-order L² time space. -/
theorem transport_regularization_commutator {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (v : TimeLp T (SobolevSpace period (s+1))) :
    Filter.Tendsto (fun n =>
      transportTime period hs L hL T hT u
        ((heatOperator period (s+1) (regularizerVariance n)).compLpL 2 (timeMeasure T) v) -
      (heatOperator period s (regularizerVariance n)).compLpL 2 (timeMeasure T)
        (transportTime period hs L hL T hT u v)) Filter.atTop (𝓝 0) :=
  heat_time_commutator_tendsto period s (s+1) T hT (transportPath period hs L hL T u) v

end EulerTimeSobolevTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual energy-order Bochner representatives of the nonlinear correction source and pressure. -/

noncomputable section

namespace EulerTimeCorrectionSource

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevNonlinearCompatibility
  EulerSobolevCorrectionCompatibility EulerGevreyOrderZero EulerAsymmetricTransport EulerSobolevTransport
  EulerTimeLp EulerTimeSobolevTransport EulerVolterraConvolution EulerCorrectionOperators
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance timeCorrectionGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance timeCorrectionSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual order-zero source is a continuous path on the energy Sobolev level. -/
def orderZeroPath {s : ℕ} (hs : 6 ≤ s) (T : ℝ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s+1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s)) : C(Icc (0 : ℝ) T, SobolevSpace period s) :=
  ⟨fun t => orderZeroSource period hs L hL (C0 t) (fun i => C i t) (z t) (r t) (e t),
    orderZeroSource_continuous period hs L hL C0 C0.continuous (fun t i => C i t) (fun i => (C i).continuous)
      z r e z.continuous r.continuous e.continuous⟩

/-- The genuine energy-order raw correction source uses the constructed higher derivative only in its top transport. -/
def rawSourceTime {s : ℕ} (hs : 6 ≤ s) (T : ℝ) (hT : 0 ≤ T)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s+1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (U : TimeLp T (SobolevSpace period (s+1))) : TimeLp T (SobolevSpace period s) :=
  transportTime period hs L hL T hT
    ((truncateOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) z + e) U +
      pathLp T hT (orderZeroPath period hs T L hL C0 C z r e)

/-- The Bochner raw source has exactly the actual transport-plus-order-zero representative. -/
theorem rawSourceTime_ae {s : ℕ} (hs : 6 ≤ s) (T : ℝ) (hT : 0 ≤ T)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s+1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (U : TimeLp T (SobolevSpace period (s+1))) :
    (rawSourceTime period hs T hT L hL C0 C z r e U : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t => asymmetricTransport period hs L hL
        (truncateOperator period s (extendPath T hT z t) + extendPath T hT e t) (U t) +
          extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t := by
  let b := (truncateOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) z + e
  let F := orderZeroPath period hs T L hL C0 C z r e
  filter_upwards [Lp.coeFn_add (transportTime period hs L hL T hT b U) (pathLp T hT F),
    transportTime_ae period hs L hL T hT b U, pathLp_ae T hT F] with t h1 h2 h3
  simp only [Pi.add_apply] at h1
  exact h1.trans (congrArg₂ (fun x y : SobolevSpace period s => x+y) h2 h3)

/-- Restricting genuine asymmetric transport and its constructed state recovers the original lower-level nonlinearity. -/
theorem restrict_transport_state {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (b e : SobolevSpace period (q+1)) (U : SobolevSpace period ((q+1)+1))
    (hU : truncateOperator period (q+1) U = e) :
    truncateOperator period q (asymmetricTransport period (by omega : 6 ≤ q+1) L hL b U) =
      transportBilinear period hq L hL b e := by
  have hb : restrictOperator period (by omega : q ≤ q+1) b = truncateOperator period q b := by
    apply value_injective period
    rfl
  have hUr : restrictOperator period (by omega : q+1 ≤ (q+1)+1) U = e := by
    exact hU
  have h := restrict_asymmetricTransport period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1) L hL b U
  have he := congrArg₂ (fun x : SobolevSpace period q => fun y : SobolevSpace period (q+1) =>
    asymmetricTransport period hq L hL x y) hb hUr
  exact h.trans (he.trans (asymmetricTransport_eq period hq L hL b e))

/-- The upgraded raw source restricts to the literal lower-order correction equation. -/
theorem restrict_raw_source {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (A0 : SmoothCoefficient period) (KP0 : CoefficientJet period standardDirection (q+1) A0)
    (KQ0 : CoefficientJet period standardDirection q A0) (A : Fin 3 → SmoothCoefficient period)
    (KP : ∀ i, CoefficientJet period standardDirection (q+1) (A i))
    (KQ : ∀ i, CoefficientJet period standardDirection q (A i))
    (z : SobolevSpace period ((q+1)+1)) (r e : SobolevSpace period (q+1))
    (U : SobolevSpace period ((q+1)+1)) (hU : truncateOperator period (q+1) U = e) :
    truncateOperator period q
      (asymmetricTransport period (by omega : 6 ≤ q+1) L hL (truncateOperator period (q+1) z+e) U +
        orderZeroSource period (by omega : 6 ≤ q+1) L hL (coefficientSobolevOperator period KP0)
          (fun i => coefficientSobolevOperator period (KP i)) z r e) =
      transportBilinear period hq L hL (truncateOperator period (q+1) z+e) e +
        orderZeroSource period hq L hL (coefficientSobolevOperator period KQ0)
          (fun i => coefficientSobolevOperator period (KQ i))
          (truncateOperator period (q+1) z) (truncateOperator period q r) (truncateOperator period q e) := by
  rw [map_add]
  exact congrArg₂ (fun x y : SobolevSpace period q => x+y)
    (restrict_transport_state period hq L hL _ e U hU)
    (restrict_orderZeroSource period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1)
      L hL A0 KP0 KQ0 A KP KQ z r e)

/-- The actual positive coercive pressure operator is a continuous energy-order time path. -/
def positivePressurePath {s : ℕ} (T : ℝ) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G.coefficient t).coefficient x v,v⟫_ℝ) :
    C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s) :=
  ⟨fun t => pressureSobolevOperator period (G.jet t) κ m c hc (hpos t),
    continuous_iff_continuousAt.mpr (fun t => pressureSobolev_continuousAt period G.coefficient G.jet κ m c hc hpos t G.continuous.continuousAt)⟩

/-- The actual signed PDE pressure belongs to the full energy-order Bochner space. -/
def pressureTime {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G.coefficient t).coefficient x v,v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) : TimeLp T (SobolevSpace period s) :=
  -(timeMultiplier T hT (positivePressurePath period T G κ m c hc hpos) F)

/-- The actual projected mild forcing belongs to the full energy-order Bochner space. -/
def projectedTime {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G.coefficient t).coefficient x v,v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) : TimeLp T (SobolevSpace period s) :=
  -(timeMultiplier T hT (pressureProjectionPath period G.coefficient G.jet κ m c hc hpos G.continuous) F)

/-- The signed pressure time field is the literal unique coercive pressure solve almost everywhere. -/
theorem pressureTime_ae {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G.coefficient t).coefficient x v,v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) :
    (pressureTime period T hT G κ m c hc hpos F : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t => -(pressureSobolevOperator period (G.jet (projIcc 0 T hT t)) κ m c hc (hpos _) (F t)) := by
  filter_upwards [Lp.coeFn_neg (timeMultiplier T hT (positivePressurePath period T G κ m c hc hpos) F),
    timeMultiplier_ae T hT (positivePressurePath period T G κ m c hc hpos) F] with t h1 h2
  simp only [Pi.neg_apply] at h1
  exact h1.trans (congrArg (fun x : SobolevSpace period s => -x) h2)

/-- The projected time field is exactly the pressure-projected nonlinear mild forcing almost everywhere. -/
theorem projectedTime_ae {s : ℕ} (T : ℝ) (hT : 0 ≤ T) (G : CoefficientPath period s (Icc (0 : ℝ) T))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G.coefficient t).coefficient x v,v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period s)) :
    (projectedTime period T hT G κ m c hc hpos F : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t => -(projectedSourceOperator period (G.jet (projIcc 0 T hT t)) κ m c hc (hpos _) (F t)) := by
  filter_upwards [Lp.coeFn_neg (timeMultiplier T hT (pressureProjectionPath period G.coefficient G.jet κ m c hc hpos G.continuous) F),
    timeMultiplier_ae T hT (pressureProjectionPath period G.coefficient G.jet κ m c hc hpos G.continuous) F] with t h1 h2
  simp only [Pi.neg_apply] at h1
  exact h1.trans (congrArg (fun x : SobolevSpace period s => -x) h2)

end EulerTimeCorrectionSource
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact almost-everywhere restriction of the actual nonlinear source and pressure time fields. -/

noncomputable section

namespace EulerTimeCorrectionSource

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevNonlinearCompatibility
  EulerGevreyOrderZero EulerSobolevTransport EulerTimeLp EulerVolterraConvolution EulerCorrectionOperators
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance timeRestrictGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance timeRestrictSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The literal lower-order raw correction source obtained from genuine higher coefficient data. -/
def lowerRawValue {q : ℕ} (hq : 6 ≤ q) (T : ℝ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : CoefficientPath period (q+1) (Icc (0 : ℝ) T))
    (C : Fin 3 → CoefficientPath period (q+1) (Icc (0 : ℝ) T))
    (K0 : ∀ t, CoefficientJet period standardDirection q (C0.coefficient t))
    (K : ∀ i t, CoefficientJet period standardDirection q ((C i).coefficient t))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period ((q+1)+1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) : SobolevSpace period q :=
  transportBilinear period hq L hL (truncateOperator period (q+1) (z t)+e t) (e t) +
    orderZeroSource period hq L hL (coefficientSobolevOperator period (K0 t))
      (fun i => coefficientSobolevOperator period (K i t)) (truncateOperator period (q+1) (z t))
      (truncateOperator period q (r t)) (truncateOperator period q (e t))

/-- The constructed energy-order raw source is a genuine higher regularity representative of the original correction source. -/
theorem rawSourceTime_restriction {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : CoefficientPath period (q+1) (Icc (0 : ℝ) T))
    (C : Fin 3 → CoefficientPath period (q+1) (Icc (0 : ℝ) T))
    (K0 : ∀ t, CoefficientJet period standardDirection q (C0.coefficient t))
    (K : ∀ i t, CoefficientJet period standardDirection q ((C i).coefficient t))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period ((q+1)+1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (U : TimeLp T (SobolevSpace period ((q+1)+1)))
    (hU : (fun t => truncateOperator period (q+1) (U t)) =ᵐ[timeMeasure T] extendPath T hT e) :
    (fun t => truncateOperator period q
      (rawSourceTime period (by omega : 6 ≤ q+1) T hT L hL C0.operatorPath (fun i => (C i).operatorPath) z r e U t)) =ᵐ[timeMeasure T]
      fun t => lowerRawValue period hq T L hL C0 C K0 K z r e (projIcc 0 T hT t) := by
  filter_upwards [rawSourceTime_ae period (by omega : 6 ≤ q+1) T hT L hL C0.operatorPath
    (fun i => (C i).operatorPath) z r e U, hU] with t ht hu
  have h := restrict_raw_source period hq L hL (C0.coefficient (projIcc 0 T hT t))
    (C0.jet (projIcc 0 T hT t)) (K0 (projIcc 0 T hT t))
    (fun i => (C i).coefficient (projIcc 0 T hT t))
    (fun i => (C i).jet (projIcc 0 T hT t)) (fun i => K i (projIcc 0 T hT t))
    (extendPath T hT z t) (extendPath T hT r t) (extendPath T hT e t) (U t) hu
  exact (congrArg (truncateOperator period q) ht).trans h

/-- Actual signed coercive pressure commutes with the energy-to-source Sobolev restriction almost everywhere. -/
theorem pressureTime_restriction {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (G : CoefficientPath period (q+1) (Icc (0 : ℝ) T))
    (K : ∀ t, CoefficientJet period standardDirection q (G.coefficient t))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G.coefficient t).coefficient x v,v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period (q+1))) (f : ℝ → SobolevSpace period q)
    (hF : (fun t => truncateOperator period q (F t)) =ᵐ[timeMeasure T] f) :
    (fun t => truncateOperator period q (pressureTime period T hT G κ m c hc hpos F t)) =ᵐ[timeMeasure T]
      fun t => -(pressureSobolevOperator period (K (projIcc 0 T hT t)) κ m c hc (hpos _) (f t)) := by
  filter_upwards [pressureTime_ae period T hT G κ m c hc hpos F, hF] with t ht hf
  have hp := restrict_pressure period (by omega : q ≤ q+1) (G.jet (projIcc 0 T hT t))
    (K (projIcc 0 T hT t)) κ m c hc (hpos _) (F t)
  have hp' : truncateOperator period q
      (-(pressureSobolevOperator period (G.jet (projIcc 0 T hT t)) κ m c hc (hpos _) (F t))) =
      -(pressureSobolevOperator period (K (projIcc 0 T hT t)) κ m c hc (hpos _) (f t)) := by
    rw [map_neg]
    exact congrArg (fun x : SobolevSpace period q => -x)
      (hp.trans (congrArg (pressureSobolevOperator period (K (projIcc 0 T hT t)) κ m c hc (hpos _)) hf))
  exact (congrArg (truncateOperator period q) ht).trans hp'

/-- The actual projected nonlinear mild source restricts to the original forcing almost everywhere. -/
theorem projectedTime_restriction {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (G : CoefficientPath period (q+1) (Icc (0 : ℝ) T))
    (K : ∀ t, CoefficientJet period standardDirection q (G.coefficient t))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G.coefficient t).coefficient x v,v⟫_ℝ)
    (F : TimeLp T (SobolevSpace period (q+1))) (f : ℝ → SobolevSpace period q)
    (hF : (fun t => truncateOperator period q (F t)) =ᵐ[timeMeasure T] f) :
    (fun t => truncateOperator period q (projectedTime period T hT G κ m c hc hpos F t)) =ᵐ[timeMeasure T]
      fun t => -(projectedSourceOperator period (K (projIcc 0 T hT t)) κ m c hc (hpos _) (f t)) := by
  filter_upwards [projectedTime_ae period T hT G κ m c hc hpos F, hF] with t ht hf
  have hp := restrict_projectedSource period (by omega : q ≤ q+1) (G.jet (projIcc 0 T hT t))
    (K (projIcc 0 T hT t)) κ m c hc (hpos _) (F t)
  have hp' : truncateOperator period q
      (-(projectedSourceOperator period (G.jet (projIcc 0 T hT t)) κ m c hc (hpos _) (F t))) =
      -(projectedSourceOperator period (K (projIcc 0 T hT t)) κ m c hc (hpos _) (f t)) := by
    rw [map_neg]
    exact congrArg (fun x : SobolevSpace period q => -x)
      (hp.trans (congrArg (projectedSourceOperator period (K (projIcc 0 T hT t)) κ m c hc (hpos _)) hf))
  exact (congrArg (truncateOperator period q) ht).trans hp'

end EulerTimeCorrectionSource
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed Bochner correction source is literally the higher-order nonlinear correction almost everywhere. -/

noncomputable section

namespace EulerTimeCorrectionStrongIdentity

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerAsymmetricTransport
  EulerSobolevTransport EulerTimeLp EulerVolterraConvolution EulerTimeCorrectionSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine raw source is the literal transport of the actual higher-order representative plus the prescribed lower-order terms. -/
theorem rawSourceTime_transport_ae {s : ℕ} (hs : 6 ≤ s) (T : ℝ) (hT : 0 ≤ T)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (C : Fin 3 → C(Icc (0 : ℝ) T, SobolevSpace period s →L[ℝ] SobolevSpace period s))
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s+1)))
    (r e : C(Icc (0 : ℝ) T, SobolevSpace period s)) (U : TimeLp T (SobolevSpace period (s+1)))
    (hU : (fun t => truncateOperator period s (U t)) =ᵐ[timeMeasure T] extendPath T hT e) :
    (rawSourceTime period hs T hT L hL C0 C z r e U : ℝ → SobolevSpace period s) =ᵐ[timeMeasure T]
      fun t => transportBilinear period hs L hL (extendPath T hT z t + U t) (U t) +
        extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t := by
  filter_upwards [rawSourceTime_ae period hs T hT L hL C0 C z r e U, hU] with t hraw hu
  have ht := asymmetricTransport_eq period hs L hL (extendPath T hT z t + U t) (U t)
  have hv : truncateOperator period s (extendPath T hT z t + U t) =
      truncateOperator period s (extendPath T hT z t) + extendPath T hT e t :=
    (map_add (truncateOperator period s) (extendPath T hT z t) (U t)).trans
      (congrArg (fun x : SobolevSpace period s => truncateOperator period s (extendPath T hT z t)+x) hu)
  have ht' := (congrArg (fun x : SobolevSpace period s => asymmetricTransport period hs L hL x (U t)) hv).symm.trans ht
  exact hraw.trans (congrArg (fun v : SobolevSpace period s => v +
    extendPath T hT (orderZeroPath period hs T L hL C0 C z r e) t) ht')

/-- The continuous transport velocity and its higher Sobolev representative have the same actual L² value almost everywhere. -/
theorem transport_velocity_value_ae {s : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period (s+1))) (e : C(Icc (0 : ℝ) T, SobolevSpace period s))
    (U : TimeLp T (SobolevSpace period (s+1)))
    (hU : (fun t => truncateOperator period s (U t)) =ᵐ[timeMeasure T] extendPath T hT e) :
    (fun t => value period (truncateOperator period s (extendPath T hT z t) + extendPath T hT e t)) =ᵐ[timeMeasure T]
      fun t => value period (extendPath T hT z t + U t) := by
  filter_upwards [hU] with t ht
  rw [← ht]
  exact congrArg (value period) (map_add (truncateOperator period s) (extendPath T hT z t) (U t)).symm

end EulerTimeCorrectionStrongIdentity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal metric, loss, and forcing paths for the actual full-order word regularization. -/

noncomputable section

namespace EulerRegularizedMetricPaths

open MeasureTheory Set EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolevSpace
  EulerRegularizedEnergyFamily EulerMetricPathConvergence EulerWeightedForcingTime EulerSobolevEnergyPaths
  EulerFamilyNormTime EulerTimeLp EulerVolterraConvolution EulerPacketWeights EulerWeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine continuous path of L² multipliers from the given actual smooth coefficient family. -/
def metricOperatorPath (T : ℝ) (K : Icc (0 : ℝ) T → SmoothCoefficient period)
    (hK : Continuous (fun t => (K t).operator)) : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period) :=
  ⟨fun t => (K t).operator, hK⟩

omit [Fact (0 < period)] in
/-- The literal scalar metric-growth and radius-loss coefficients are integrable for continuous time paths. -/
theorem coefficient_path_integrable (T : ℝ) (hT : 0 ≤ T)
    (w a b : C(Icc (0 : ℝ) T, ℝ)) (n : ℕ) :
    IntegrableOn (fun r => extendPath T hT w r * extendPath T hT a r +
      extendPath T hT b r * (n : ℝ) * extendPath T hT w r) (Icc 0 T) :=
  (((extendPath_continuous T hT w).mul (extendPath_continuous T hT a)).add
    (((extendPath_continuous T hT b).mul_const (n : ℝ)).mul (extendPath_continuous T hT w))).continuousOn.integrableOn_Icc

/-- The literal finite forcing coefficient is integrable for genuine continuous family paths. -/
theorem forcing_path_integrable {β : Type*} [Fintype β] (T : ℝ) (hT : 0 ≤ T)
    (w d : C(Icc (0 : ℝ) T, ℝ)) (f : C(Icc (0 : ℝ) T, β → LiftL2 period)) :
    IntegrableOn (fun r => extendPath T hT w r * (extendPath T hT d r *
      EulerFiniteMetricEnergy.familyNorm (extendPath T hT f r))) (Icc 0 T) :=
  ((extendPath_continuous T hT w).mul ((extendPath_continuous T hT d).mul
    (familyNorm_lipschitz.continuous.comp (extendPath_continuous T hT f)))).continuousOn.integrableOn_Icc

variable {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}

/-- The computed metric path is exactly the actual factorial-weighted metric sum on the regularized fields. -/
theorem regularized_metric_path_eq (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (order : α → ℕ) (R : C(Icc (0 : ℝ) T, ℝ))
    (K : Icc (0 : ℝ) T → SmoothCoefficient period) (hK : Continuous (fun t => (K t).operator))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (r : ℝ) :
    weightedMetricSum (extendPath T hT R r) order (K (projIcc 0 T hT r)).operator
      (fun i j => value period (extendPath T hT
        (EulerRegularizedWordEquation.regularizedWordPath period (hd i j) n (w i j) T u) r)) =
    extendPath T hT (weightedMetricPath T (fun i => gevreyWeightPath T R (order i))
      (metricOperatorPath period T K hK) (regularizedValueFamily period d w hd n T u)) r := by
  change _ = weightedMetricPath T _ _ _ (projIcc 0 T hT r)
  rw [weightedMetricPath_apply]
  rfl

/-- The computed radius-loss path is exactly the actual order-weighted metric sum. -/
theorem regularized_loss_path_eq (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (order : α → ℕ) (R : C(Icc (0 : ℝ) T, ℝ))
    (K : Icc (0 : ℝ) T → SmoothCoefficient period) (hK : Continuous (fun t => (K t).operator))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (r : ℝ) :
    weightedMetricLoss (extendPath T hT R r) order (K (projIcc 0 T hT r)).operator
      (fun i j => value period (extendPath T hT
        (EulerRegularizedWordEquation.regularizedWordPath period (hd i j) n (w i j) T u) r)) =
    extendPath T hT (weightedMetricPath T (fun i => gevreyLossWeightPath T R (order i))
      (metricOperatorPath period T K hK) (regularizedValueFamily period d w hd n T u)) r := by
  change _ = weightedMetricPath T _ _ _ (projIcc 0 T hT r)
  rw [weightedMetricPath_apply]
  rfl

/-- The computed forcing path is exactly the actual weighted family norm of the regularized PDE forcing. -/
theorem regularized_forcing_path_eq (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (order : α → ℕ) (R : C(Icc (0 : ℝ) T, ℝ))
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q)) (r : ℝ) :
    weightedForcingSum (extendPath T hT R r) order
      (fun i j => extendPath T hT
        (EulerRegularizedForcingWord.forcingWordPath period (hd i j) n (w i j) T A G u f p) r) =
    extendPath T hT (weightedForcingPath T (fun i => gevreyWeightPath T R (order i))
      (regularizedForcingFamily period d w hd n T A G u f p)) r := by
  change _ = weightedForcingPath T _ _ (projIcc 0 T hT r)
  rw [weightedForcingPath_apply]
  rfl

end EulerRegularizedMetricPaths
end
end EulerChunkUnit

section EulerChunkUnit

/-! Constructed nonlinear time fields and their exact full-order metric forcing for the Euler correction. -/

noncomputable section

namespace EulerCorrectionEnergyTime

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerCorrectionOperators EulerTimeCorrectionSource
  EulerTimeCorrectionStrongIdentity EulerSobolevWordValueIdentity EulerTimeLp EulerVolterraConvolution
  EulerRegularizedEnergyFamily EulerRegularizedForcingRepresentative EulerRegularizedMetricPaths
  EulerRegularizedTopBlocks EulerTransportL2Time EulerWeightedForcingTime EulerSobolevEnergyPaths
  EulerEnergyWordCoordinates EulerProjectedEnergyForcing EulerGevreyCorrectionForcing
  EulerGevreyMetricComparison EulerBaseWordMetric EulerSobolevTransport EulerSobolevCoefficientPressure
  EulerMildTopWord EulerFiniteMetricEnergy EulerWeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A local concrete normed-group instance for the actual cylinder Sobolev scale. -/
local instance correctionTimeGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- A local concrete real normed-space instance for the actual cylinder Sobolev scale. -/
local instance correctionTimeSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual continuous background-plus-error velocity at the energy level. -/
def velocityPath {q : ℕ} {T : ℝ} (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)) :=
  (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) D.approximation + e

/-- The actual continuous order-zero source along the original energy-level solution. -/
def lowerOrderPath {q : ℕ} (hq : 6 ≤ q+1) {T : ℝ} (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)) :=
  orderZeroPath period hq T (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i => (D.quadratic i).operatorPath) D.approximation D.residual e

/-- The genuine full energy-order nonlinear raw time field, constructed using maximal regularity. -/
def rawTime {q : ℕ} (hq : 6 ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q))) :
    TimeLp T (SobolevSpace period (q+1)) :=
  rawSourceTime period hq T hT (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i => (D.quadratic i).operatorPath) D.approximation D.residual e
    (reindexMaximalTime period q T U)

/-- The actual full energy-order projected nonlinear forcing belongs to Bochner L² time. -/
def sourceTime {q : ℕ} (hq : 6 ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q))) :
    TimeLp T (SobolevSpace period (q+1)) :=
  projectedTime period T hT D.metric D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos
    (rawTime period hq T hT D e U)

/-- The actual signed coercive pressure has full energy-order Bochner regularity. -/
def signedPressureTime {q : ℕ} (hq : 6 ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q))) :
    TimeLp T (SobolevSpace period (q+1)) :=
  pressureTime period T hT D.metric D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos
    (rawTime period hq T hT D e U)

/-- The actual limiting weighted word forcing constructed from the genuine correction time fields. -/
def weightedCorrectionForcing {q : ℕ} (hq : 6 ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (R : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q))) : TimeLp T ℝ :=
  weightedForcingTime T hT (fun I : ExternalWord N => gevreyWeightPath T R I.1.val)
    (forcingFamilyTime period energyLength energyWord (energyLength_le hN) T hT
      (transportL2Path period (by omega : 3 ≤ q+1) D.κ D.direction T (velocityPath period D e))
      (metricOperatorPath period T D.metric.coefficient hG) U
      (sourceTime period hq T hT D e U) (signedPressureTime period hq T hT D e U))

/-- The seven literal spatial correction terms evaluated on an actual higher Sobolev representative. -/
def correctionArray {q : ℕ} (hq : 6 ≤ q+1) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (K6 : ∀ t, CoefficientJet period standardDirection 6 (D.metric.coefficient t))
    (N : ℕ) (hN : N+6 ≤ q+1) (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (V : SobolevSpace period ((q+1)+1)) (τ : Icc (0 : ℝ) T) : ExternalWord N → BaseWord 6 → LiftL2 period :=
  let f := lowerOrderPath period hq D e τ
  correctionForcing period hq (D.metric.jet τ) (K6 τ) N hN (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (D.approximation τ+V) V f
    (pressureSobolevOperator period (D.metric.jet τ) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos τ) f)
    (pressureSobolevOperator period (D.metric.jet τ) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos τ)
      (transportBilinear period hq (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (D.approximation τ+V) V))

/-- The constructed actual weighted time forcing is exactly the seven genuine correction terms almost everywhere. -/
theorem weightedCorrectionForcing_ae {q : ℕ} (hq : 6 ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (K6 : ∀ t, CoefficientJet period standardDirection 6 (D.metric.coefficient t))
    (N : ℕ) (hN : N+6 ≤ q+1) (R : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e)) Filter.atTop (𝓝 U)) :
    (weightedCorrectionForcing period hq T hT D hG N hN R e U : ℝ → ℝ) =ᵐ[timeMeasure T]
      fun t => weightedForcingSum (R (projIcc 0 T hT t)) (fun I : ExternalWord N => I.1.val)
        (correctionArray period hq D K6 N hN e (reindexMaximalTime period q T U t) (projIcc 0 T hT t)) := by
  let V := reindexMaximalTime period q T U
  let A := transportL2Path period (by omega : 3 ≤ q+1) D.κ D.direction T (velocityPath period D e)
  let G := metricOperatorPath period T D.metric.coefficient hG
  let F := sourceTime period hq T hT D e U
  let P := signedPressureTime period hq T hT D e U
  let raw := rawTime period hq T hT D e U
  have hV := reindexMaximalTime_restriction period T hT e U hU
  have hr := rawSourceTime_transport_ae period hq T hT (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i => (D.quadratic i).operatorPath) D.approximation D.residual e V hV
  have hv := transport_velocity_value_ae period T hT D.approximation e V hV
  filter_upwards [weighted_forcing_ae period energyLength energyWord (energyLength_le hN) T hT
      (fun I : ExternalWord N => gevreyWeightPath T R I.1.val) A G U F P,
    hr, hv, reindexMaximalTime_value period q T U,
    projectedTime_ae period T hT D.metric D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos raw,
    pressureTime_ae period T hT D.metric D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos raw]
    with t hweight hraw hvel hVU hF hP
  change weightedForcingTime T hT _ (forcingFamilyTime period energyLength energyWord (energyLength_le hN) T hT A G U F P) t = _
  rw [hweight]
  apply Finset.sum_congr rfl
  intro I _
  apply congrArg (fun v : BaseWord 6 → LiftL2 period => EulerPacketWeights.weight (R (projIcc 0 T hT t)) I.1.val * familyNorm v)
  funext a
  let τ := projIcc 0 T hT t
  change word period (F t) (energyLength_le hN I a) (energyWord I a) +
    transportL2Path period (by omega : 3 ≤ q+1) D.κ D.direction T (velocityPath period D e) τ
      (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) (U t)) +
    (D.metric.coefficient τ).operator (word period (P t) (energyLength_le hN I a) (energyWord I a)) = _
  rw [transportL2Path_apply]
  exact EulerProjectedForcingFields.forcing_word_of_actual_fields period hq (D.metric.jet τ) (K6 τ) N hN
    D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos τ)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (velocityPath period D e τ) (D.approximation τ+V t) (V t) (U t) hvel hVU.symm
    (lowerOrderPath period hq D e τ) (raw t) (F t) (P t) hraw hF hP I a
    (by have := energyLength_le hN I a; omega)

end EulerCorrectionEnergyTime
end
end EulerChunkUnit

section EulerChunkUnit

/-! Explicit cutoff-independent coefficient and inverse constants in the nonlinear correction estimate. -/

noncomputable section

namespace EulerGevreyUniformConstants

open EulerLiftedGradientSpace EulerCylinderSobolev EulerSpatialSobolevInverse EulerJetProductBounds
  EulerH6Pressure EulerSobolevGevreyOperators EulerBasePressureCommutator EulerPacketWeights
  EulerPressureCommutatorWeights

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- The fixed H⁶ coefficient block is bounded by 448 times the base coefficient bound. -/
theorem coefficientBlock_zero_le {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A) (L : ℝ)
    (hL : ∀ r ≤ 6, boundLevel period K r ≤ L) : coefficientBlock period K 6 0 ≤ 448*L := by
  have h := Finset.sum_le_sum (s := Finset.range 7) (fun r hr => hL r (by have := Finset.mem_range.mp hr; omega))
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 64)
  calc
    _ = 64 * ∑ r ∈ Finset.range 7, boundLevel period K r := by norm_num [coefficientBlock]
    _ ≤ 64 * ∑ _r ∈ Finset.range 7, L := hh
    _ = _ := by simp; ring

omit [Fact (0 < period)] in
/-- The finite weighted coefficient sum is bounded by its base block and a geometric tail. -/
theorem weightedCoefficient_le {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hsmall : ρ*Rc ≤ 1/2)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2) :
    weightedCoefficient period K 6 N ρ ≤ coefficientBlock period K 6 0+2*(ρ*Rc) := by
  have h := positiveCoefficientSum_bound ρ Rc hρ hRc hsmall N (coefficientBlock period K 6) hcoeff
  have he : weightedCoefficient period K 6 N ρ = coefficientBlock period K 6 0+
      ∑ l ∈ Finset.range (N+1), weight ρ l*positivePart (coefficientBlock period K 6) l := by
    rw [weightedCoefficient, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [positivePart, Nat.add_one_ne_zero, ite_false, ite_true, mul_zero, add_zero]
    simp only [weight, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one, one_mul]
    ring
  rw [he]
  exact add_le_add le_rfl h

omit [Fact (0 < period)] in
/-- Under the fixed geometric smallness condition the coefficient multiplier bound is independent of N. -/
theorem weightedCoefficient_uniform {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (ρ Rc L : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hsmall : ρ*Rc ≤ 1/2)
    (hL : ∀ r ≤ 6, boundLevel period K r ≤ L)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2) :
    weightedCoefficient period K 6 N ρ ≤ 448*L+1 := by
  have h := weightedCoefficient_le period K N ρ Rc hρ hRc hsmall hcoeff
  have hz := coefficientBlock_zero_le period K L hL
  linarith

omit [Fact (0 < period)] in
/-- Summed positive base coefficient derivatives contribute at most 6L. -/
theorem baseCoefficientSum_le {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A) (L : ℝ)
    (hL : ∀ r ≤ 6, boundLevel period K r ≤ L) : baseCoefficientSum period K ≤ 6*L := by
  have h := Finset.sum_le_sum (s := Finset.range 6) (fun r hr => hL (r+1) (by have := Finset.mem_range.mp hr; omega))
  simpa [baseCoefficientSum] using h

omit [Fact (0 < period)] in
/-- One explicit polynomial bounds every coercive inverse at base order at most six. -/
theorem pressureConstant_le_six {q : ℕ} (hq : q ≤ 6) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection q A)
    (c L : ℝ) (hc : 0 < c) (hL : 1 ≤ L) (hcL : c⁻¹ ≤ L)
    (hcoeff : ∀ r ≤ q, boundLevel period K r ≤ L) : K.pressureConstant c ≤ (9*L)^729 := by
  have h := pressureConstant_polynomial K c L hc hL hcL hcoeff
  have he : 3^q ≤ 729 := by
    exact (Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hq).trans (by norm_num)
  exact h.trans (pow_le_pow_right₀ (by linarith : 1 ≤ 9*L) he)

omit [Fact (0 < period)] in
/-- Both fixed inverse orders needed by the actual pressure forcing have the same cutoff-independent polynomial bound. -/
theorem fixed_pressure_constants {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (c L : ℝ) (hc : 0 < c) (hL : 1 ≤ L) (hcL : c⁻¹ ≤ L)
    (hcoeff : ∀ r ≤ 6, boundLevel period K r ≤ L) :
    (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ (9*L)^729 ∧
    (EulerH6Pressure.CoefficientJet.restrict K 6 hs).pressureConstant c ≤ (9*L)^729 := by
  constructor
  · apply pressureConstant_le_six period (by norm_num : 5 ≤ 6) _ c L hc hL hcL
    intro r hr
    rw [coefficient_restrict_level period K (by omega : 5 ≤ s) hr]
    exact hcoeff r (by omega)
  · apply pressureConstant_le_six period (by norm_num : 6 ≤ 6) _ c L hc hL hcL
    intro r hr
    rw [coefficient_restrict_level period K hs hr]
    exact hcoeff r hr

end EulerGevreyUniformConstants
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact restriction compatibility of actual finite Gevrey energies and derivative losses. -/

noncomputable section

namespace EulerGevreyRestriction

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerH6Pressure EulerSobolevGevreyOperators EulerSobolevWordLevel EulerGevreyMetricComparison
  EulerGevreyDifferentiatedEquation EulerBaseWordMetric EulerGevreyBaseTransport EulerSobolevTransportCommutator

variable (period : ℝ) [Fact (0 < period)]

/-- Actual Gevrey norms are identical under every restriction retaining their derivative cutoff. -/
theorem weightedNorm_restrict {p q : ℕ} (hqp : q ≤ p) (r N : ℕ) (hN : N+r ≤ q) (ρ : ℝ)
    (u : SobolevSpace period p) :
    weightedNorm period r N ρ (restrictOperator period hqp u) = weightedNorm period r N ρ u := by
  apply Finset.sum_congr rfl
  intro n hn
  apply congrArg (fun x : ℝ => EulerPacketWeights.weight ρ n*x)
  exact blockNorm_unique period (toJet period (restrictOperator period hqp u)) (toJet period u) rfl
    (by have := Finset.mem_range.mp hn; omega) (by have := Finset.mem_range.mp hn; omega)

/-- The actual radius-loss sum is identical under every restriction retaining its cutoff. -/
theorem weightedLoss_restrict {p q : ℕ} (hqp : q ≤ p) (r N : ℕ) (hN : N+r ≤ q) (ρ : ℝ)
    (u : SobolevSpace period p) :
    weightedLoss period r N ρ (restrictOperator period hqp u) = weightedLoss period r N ρ u := by
  apply Finset.sum_congr rfl
  intro n hn
  apply congrArg (fun x : ℝ => (n : ℝ)*EulerPacketWeights.weight ρ n*x)
  exact blockNorm_unique period (toJet period (restrictOperator period hqp u)) (toJet period u) rfl
    (by have := Finset.mem_range.mp hn; omega) (by have := Finset.mem_range.mp hn; omega)

/-- Actual derivative words agree after restricting the input to any sufficiently high Sobolev level. -/
theorem wordAtLevel_restrict {p q r n : ℕ} (hqp : q ≤ p) (w : Fin n → Fin 4) (hq : n+r ≤ q)
    (u : SobolevSpace period p) :
    wordAtLevel period r n w hq (restrictOperator period hqp u) = wordAtLevel period r n w (hq.trans hqp) u := by
  apply value_injective period
  rw [wordAtLevel_value, wordAtLevel_value]
  exact EulerPressureJetIdentities.SpatialJet.word_unique _ _ rfl (by omega) (by omega) w

/-- Every literal metric-energy derivative is unchanged by a valid Sobolev restriction. -/
theorem energyValues_restrict {p q : ℕ} (hqp : q ≤ p) (r N : ℕ) (hN : N+r ≤ q)
    (u : SobolevSpace period p) :
    energyValues period r N hN (restrictOperator period hqp u) = energyValues period r N (hN.trans hqp) u := by
  funext I a
  rw [← energyWordOperator_apply, ← energyWordOperator_apply]
  change value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega)
    (wordAtLevel period r I.1.val I.2 (by have := I.1.isLt; omega) (restrictOperator period hqp u))) = _
  exact congrArg (fun x => value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega) x))
    (wordAtLevel_restrict period hqp I.2 (by have := I.1.isLt; omega) u)

/-- The complete-solution truncation leaves every retained actual Gevrey norm unchanged. -/
theorem weightedNorm_truncate {s : ℕ} (r N : ℕ) (hN : N+r ≤ s) (ρ : ℝ)
    (u : SobolevSpace period (s+1)) :
    weightedNorm period r N ρ (truncateOperator period s u) = weightedNorm period r N ρ u :=
  weightedNorm_restrict period (by omega : s ≤ s+1) r N hN ρ u

/-- The complete-solution truncation leaves the retained radius-loss sum unchanged. -/
theorem weightedLoss_truncate {s : ℕ} (r N : ℕ) (hN : N+r ≤ s) (ρ : ℝ)
    (u : SobolevSpace period (s+1)) :
    weightedLoss period r N ρ (truncateOperator period s u) = weightedLoss period r N ρ u :=
  weightedLoss_restrict period (by omega : s ≤ s+1) r N hN ρ u

end EulerGevreyRestriction
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear correction forcing with explicit constants independent of the derivative cutoff. -/

noncomputable section

namespace EulerGevreyCorrectionBound

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerBasePressureCommutator EulerBaseTransportL2 EulerH6Nonlinear EulerSobolevTransportCommutator
  EulerGevreyPressureTransport EulerSobolevCoefficientPressure EulerGevreyUniformConstants
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero

variable (period : ℝ) [Fact (0 < period)]

/-- The coefficient multiplying the actual order-zero forcing. -/
def sourceConstant (B M : ℝ) : ℝ := 1+2*M*(3136*B+1)

/-- The coefficient for actual base transport and the lower-order nonlinear pressure commutator. -/
def transportConstant (B M : ℝ) : ℝ :=
  5461*baseTransportConstant period + 2688*B*(8*M*(5460*lowerProductConstant period 3))

/-- The coefficient for the actual external radius loss. -/
def lossConstant (M : ℝ) : ℝ := (4+32*M)*productConstant period 3

omit [Fact (0 < period)] in
theorem sourceConstant_nonneg {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) : 0 ≤ sourceConstant B M := by
  unfold sourceConstant
  positivity

theorem transportConstant_nonneg {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) : 0 ≤ transportConstant period B M := by
  unfold transportConstant
  exact add_nonneg (mul_nonneg (by norm_num) (baseTransportConstant_nonneg period))
    (mul_nonneg (mul_nonneg (by norm_num) hB)
      (mul_nonneg (mul_nonneg (by norm_num) hM) (mul_nonneg (by norm_num) (lowerProductConstant_nonneg period 3))))

theorem lossConstant_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ lossConstant period M :=
  mul_nonneg (by linarith) (productConstant_nonneg period 3)

/-- The actual full forcing is bounded with constants depending only on fixed base coefficient bounds and the fixed inverse majorant. -/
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
        lossConstant period M*(ρ⁻¹+Rc)*weightedNorm period 6 N ρ u*weightedLoss period 6 N ρ v := by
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
  have hlf : (4*productConstant period 3)*ρ⁻¹+32*Rc*M*productConstant period 3 ≤ lossConstant period M*(ρ⁻¹+Rc) := by
    have h1 := mul_nonneg (productConstant_nonneg period 3) hRc
    have h2 := mul_nonneg (mul_nonneg hM0 (productConstant_nonneg period 3)) (inv_nonneg.mpr hρ.le)
    unfold lossConstant
    nlinarith only [h1,h2]
  have h := correctionForcing_bound period hs K K0 κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase5 hbase6 hsmall hcoeff L hL u v f
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hsf (weightedNorm_nonneg period 6 N ρ hρ f))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htf (weightedNorm_nonneg period 6 N ρ hρ u))
      (weightedNorm_nonneg period 6 N ρ hρ v)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlf (weightedNorm_nonneg period 6 N ρ hρ u))
      (weightedLoss_nonneg period 6 N ρ hρ v)))

end EulerGevreyCorrectionBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! The scalar polynomial majorant derived from the actual nonlinear Euler correction forcing. -/

noncomputable section

namespace EulerGevreyNonlinearEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound

variable (period : ℝ) [Fact (0 < period)]

/-- Uniform bounds on the actual background and coefficient paths give the source's residual-linear-quadratic majorant. -/
theorem orderZeroSource_uniform {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SmoothCoefficient period) (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s C0)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period standardDirection s (C i))
    (z e : SobolevSpace period (s+1)) (r : SobolevSpace period s)
    (B0 B1 A0 A2 R : ℝ) (hA2 : 0 ≤ A2)
    (hB0 : weightedNorm period 6 N ρ z ≤ B0)
    (hB1 : (∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i z)) ≤ B1)
    (hA0 : weightedCoefficient period K0 6 N ρ ≤ A0)
    (hA : (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) ≤ A2)
    (hR : weightedNorm period 6 N ρ r ≤ R) :
    weightedNorm period 6 N ρ (orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
      (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)) ≤
      R+(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)*weightedNorm period 6 N ρ e+
        A2*productConstant period 3*(weightedNorm period 6 N ρ e)^2 := by
  have h := orderZeroSource_bound period hs N hN ρ hρ L hL C0 K0 C K z r (truncateOperator period s e)
  simp only [weightedNorm_truncate period 6 N hN ρ] at h
  have hP := productConstant_nonneg period 3
  have hE := weightedNorm_nonneg period 6 N ρ hρ e
  have hZ := weightedNorm_nonneg period 6 N ρ hρ z
  have hquad := mul_le_mul_of_nonneg_right hA hP
  have hcross := mul_le_mul hquad hB0 hZ (mul_nonneg hA2 hP)
  have hlin := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB1 hP) hA0)
    (mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 2))
  have hlin' : productConstant period 3*(∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i z))+
      weightedCoefficient period K0 6 N ρ+
      2*(∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ)*productConstant period 3*weightedNorm period 6 N ρ z ≤
      productConstant period 3*B1+A0+2*A2*productConstant period 3*B0 := by
    nlinarith only [hlin]
  exact h.trans (add_le_add (add_le_add hR (mul_le_mul_of_nonneg_right hlin' hE))
    (mul_le_mul_of_nonneg_right hquad (sq_nonneg _)))

/-- The exact scalar assembly of the three already proved nonlinear forcing estimates. -/
theorem polynomial_assembly (S T D B P B1 A0 A2 R E Y V F H : ℝ)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hD : 0 ≤ D) (hE : 0 ≤ E) (hY : 0 ≤ Y)
    (hV : V ≤ B+E) (hF : F ≤ R+(P*B1+A0+2*A2*P*B)*E+A2*P*E^2)
    (hH : H ≤ S*F+T*V*E+D*V*Y) :
    H ≤ S*R+(S*(P*B1+A0+2*A2*P*B)+T*B)*E+(S*A2*P+T)*E^2+D*(B+E)*Y := by
  have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF hS)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hT) hE))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hD) hY)
  exact hH.trans (h.trans_eq (by ring))

/-- All literal forcing terms of the Euler correction have the source's scalar nonlinear majorant.
Every norm and pressure in the left side is the actual constructed Sobolev object. -/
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
    (B0 B1 A0 A2 R : ℝ) (hA2 : 0 ≤ A2)
    (hz : weightedNorm period 6 N ρ z ≤ B0)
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
      (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)+transportConstant period B M*B0)*
        weightedNorm period 6 N ρ e+
      (sourceConstant B M*A2*productConstant period 3+transportConstant period B M)*(weightedNorm period 6 N ρ e)^2+
      lossConstant period M*(ρ⁻¹+Rc)*(B0+weightedNorm period 6 N ρ e)*weightedLoss period 6 N ρ e := by
  let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
    (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
  have hf := orderZeroSource_uniform period hs N hN ρ hρ L hL C0 K0 C K z e r B0 B1 A0 A2 R hA2 hz hdz hC0 hC hr
  have hv := (weightedNorm_add_le period 6 N (by omega : N+6 ≤ s+1) ρ hρ z e).trans
    (add_le_add hz (le_refl (weightedNorm period 6 N ρ e)))
  have h := correctionForcing_uniform_bound period hs KG KG0 κ m c hc hpos N hN ρ Rc M B hρ hRc hM
    hbase5 hbase6 hsmall hcoeff hG hG0 L hL (z+e) e f
  exact polynomial_assembly (sourceConstant B M) (transportConstant period B M)
    (lossConstant period M*(ρ⁻¹+Rc)) B0 (productConstant period 3) B1 A0 A2 R
    (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e) (weightedNorm period 6 N ρ (z+e))
    (weightedNorm period 6 N ρ f) _
    (sourceConstant_nonneg hB (by linarith)) (transportConstant_nonneg period hB (by linarith))
    (mul_nonneg (lossConstant_nonneg period (by linarith)) (add_nonneg (inv_nonneg.mpr hρ.le) hRc))
    (weightedNorm_nonneg period 6 N ρ hρ e) (weightedLoss_nonneg period 6 N ρ hρ e) hv hf h

end EulerGevreyNonlinearEstimate
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual metric Gevrey energies, fixed norm conversion, and nonlinear scalar growth bounds. -/

noncomputable section

namespace EulerGevreyMetricEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSobolevGevreyOperators EulerSobolevTransportCommutator EulerGevreyMetricComparison
  EulerWeightedCylinderEnergy EulerFiniteMetricEnergy EulerGevreyLowNorms EulerBaseWordMetric
  EulerPacketWeights

variable (period : ℝ) [Fact (0 < period)]

/-- The actual fixed-base metric Gevrey energy of one complete Sobolev field. -/
def energyNorm {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) : ℝ :=
  weightedMetricSum ρ (fun I : ExternalWord N => I.1.val) K (energyValues period 6 N hN u)

/-- The actual metric radius-loss quantity at the same cutoff. -/
def energyLoss {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) : ℝ :=
  weightedMetricLoss ρ (fun I : ExternalWord N => I.1.val) K (energyValues period 6 N hN u)

/-- A fixed conversion factor, with no external derivative cutoff in its definition. -/
def metricAmplification (c : ℝ) : ℝ := 1+Real.sqrt 5461/c

theorem energyNorm_nonneg {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) : 0 ≤ energyNorm period N hN ρ K u :=
  Finset.sum_nonneg (fun I _ => mul_nonneg (weight_pos hρ I.1.val).le (Real.sqrt_nonneg _))

theorem energyLoss_nonneg {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) : 0 ≤ energyLoss period N hN ρ K u :=
  Finset.sum_nonneg (fun I _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg I.1.val) (weight_pos hρ I.1.val).le) (Real.sqrt_nonneg _))

omit [Fact (0 < period)] in
theorem metricAmplification_one_le {c : ℝ} (hc : 0 < c) : 1 ≤ metricAmplification c := by
  unfold metricAmplification
  exact le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) hc.le)

/-- Every actual retained Sobolev block is bounded by the metric energy with the fixed factor. -/
theorem weightedNorm_le_energy {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    weightedNorm period 6 N ρ u ≤ metricAmplification c*energyNorm period N hN ρ K u := by
  have h := weightedNorm_metric_lower period 6 N hN ρ hρ K u c hc hK
  rw [card_baseWord_six] at h
  have he := energyNorm_nonneg period N hN ρ hρ K u
  change weightedNorm period 6 N ρ u ≤ (Real.sqrt 5461/c)*energyNorm period N hN ρ K u at h
  unfold metricAmplification
  nlinarith only [h,he]

/-- The actual radius-loss sum obeys the identical fixed metric conversion. -/
theorem weightedLoss_le_energy {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    weightedLoss period 6 N ρ u ≤ metricAmplification c*energyLoss period N hN ρ K u := by
  have h := weightedLoss_metric_lower period 6 N hN ρ hρ K u c hc hK
  rw [card_baseWord_six] at h
  have he := energyLoss_nonneg period N hN ρ hρ K u
  change weightedLoss period 6 N ρ u ≤ (Real.sqrt 5461/c)*energyLoss period N hN ρ K u at h
  unfold metricAmplification
  nlinarith only [h,he]

/-- Exact scalar conversion of a Sobolev forcing polynomial to metric energy and metric radius loss. -/
theorem metric_polynomial_conversion (S0 S1 S2 D R B a E Y X Z H : ℝ)
    (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hD : 0 ≤ D) (hB : 0 ≤ B) (ha : 1 ≤ a)
    (hE0 : 0 ≤ E) (hY0 : 0 ≤ Y) (hX0 : 0 ≤ X)
    (hE : E ≤ a*X) (hY : Y ≤ a*Z)
    (hH : H ≤ S0*R+S1*E+S2*E^2+D*(B+E)*Y) :
    H ≤ S0*R+(S1*a)*X+(S2*a^2)*X^2+(D*a^2)*(B+X)*Z := by
  have ha0 : 0 ≤ a := by linarith
  have hsq : E^2 ≤ a^2*X^2 := by
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul hE hE hE0 (mul_nonneg ha0 hX0)
  have hBE : B+E ≤ a*(B+X) := by nlinarith only [hE, mul_le_mul_of_nonneg_right ha hB]
  have hBY : (B+E)*Y ≤ a^2*(B+X)*Z := by
    have h := mul_le_mul hBE hY hY0 (mul_nonneg ha0 (add_nonneg hB hX0))
    exact h.trans_eq (by ring)
  have h := add_le_add (add_le_add (add_le_add (le_refl (S0*R))
    (mul_le_mul_of_nonneg_left hE hS1)) (mul_le_mul_of_nonneg_left hsq hS2))
    (mul_le_mul_of_nonneg_left hBY hD)
  calc
    H ≤ S0*R+S1*E+S2*E^2+D*(B+E)*Y := hH
    _ = S0*R+S1*E+S2*E^2+D*((B+E)*Y) := by ring
    _ ≤ S0*R+S1*(a*X)+S2*(a^2*X^2)+D*(a^2*(B+X)*Z) := h
    _ = _ := by ring

/-- A concrete pointwise velocity bound determined by the actual metric energy. -/
def metricVelocityBound (c B X : ℝ) : NNReal :=
  (sobolevEmbeddingConstant period 6*(B+metricAmplification c*X)).toNNReal

/-- The actual background-plus-error velocity satisfies the fixed-order bound used by the metric PDE estimate. -/
theorem velocity_ae_metric {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (z e : SobolevSpace period s) (c B : ℝ) (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) (hz : weightedNorm period 6 N ρ z ≤ B) :
    ∀ᵐ x ∂liftMeasure period, ‖value period (z+e) x‖ ≤ metricVelocityBound period c B (energyNorm period N hN ρ K e) := by
  have h := value_ae_weighted period N (by omega : 6 ≤ s) ρ hρ (z+e)
  have hn := (weightedNorm_add_le period 6 N hN ρ hρ z e).trans
    (add_le_add hz (weightedNorm_le_energy period N hN ρ hρ K e c hc hK))
  have hp := mul_le_mul_of_nonneg_left hn (sobolevEmbeddingConstant_nonneg period 6)
  filter_upwards [h] with x hx
  exact (hx.trans hp).trans (Real.le_coe_toNNReal _)

end EulerGevreyMetricEstimate
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual metric Gevrey energy and radius loss as continuous paths, with exact higher-representative compatibility. -/

noncomputable section

namespace EulerEnergyMetricPaths

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerEnergyWordCoordinates
  EulerGevreyMetricEstimate EulerGevreyMetricComparison EulerBaseWordMetric EulerMetricPathConvergence
  EulerRegularizedEnergyFamily EulerSobolevEnergyPaths EulerWeightedCylinderEnergy EulerSobolevWordValueIdentity
  EulerTimeLp EulerVolterraConvolution EulerRegularizedTopBlocks
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine finite Gevrey metric energy along an actual continuous Sobolev solution. -/
def energyPath {q : ℕ} (N : ℕ) (hN : N+6 ≤ q+1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, ℝ) :=
  weightedMetricPath T (fun I : ExternalWord N => gevreyWeightPath T R I.1.val) K
    (energyValueFamily period energyLength energyWord (energyLength_le hN) T e)

/-- The genuine radius-loss metric quantity along the same actual solution. -/
def lossPath {q : ℕ} (N : ℕ) (hN : N+6 ≤ q+1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, ℝ) :=
  weightedMetricPath T (fun I : ExternalWord N => gevreyLossWeightPath T R I.1.val) K
    (energyValueFamily period energyLength energyWord (energyLength_le hN) T e)

/-- The continuous energy path is exactly the spatial metric norm at each time. -/
theorem energyPath_apply {q : ℕ} (N : ℕ) (hN : N+6 ≤ q+1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    energyPath period N hN T R K e t = energyNorm period N hN (R t) (K t) (e t) := by
  rw [energyPath, weightedMetricPath_apply]
  unfold energyNorm weightedMetricSum
  exact Finset.sum_congr rfl (fun I _ => congrArg (fun v => EulerPacketWeights.weight (R t) I.1.val *
    EulerFiniteMetricEnergy.familyMetricNorm (K t) v) (energyValueFamily_eq period 6 N hN T e I t))

/-- The continuous loss path is exactly the spatial metric radius loss at each time. -/
theorem lossPath_apply {q : ℕ} (N : ℕ) (hN : N+6 ≤ q+1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    lossPath period N hN T R K e t = energyLoss period N hN (R t) (K t) (e t) := by
  rw [lossPath, weightedMetricPath_apply]
  unfold energyLoss weightedMetricLoss
  exact Finset.sum_congr rfl (fun I _ => congrArg (fun v => (I.1.val : ℝ)*EulerPacketWeights.weight (R t) I.1.val *
    EulerFiniteMetricEnergy.familyMetricNorm (K t) v) (energyValueFamily_eq period 6 N hN T e I t))

/-- Equal actual fields at adequate derivative orders have the same literal finite metric energy. -/
theorem energyNorm_of_value_eq {p q : ℕ} (N : ℕ) (hp : N+6 ≤ p) (hq : N+6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period p) (v : SobolevSpace period q)
    (huv : value period u = value period v) : energyNorm period N hp ρ K u = energyNorm period N hq ρ K v := by
  apply congrArg (weightedMetricSum ρ (fun I : ExternalWord N => I.1.val) K)
  funext I a
  rw [energyValues_eq_word, energyValues_eq_word]
  exact word_of_value_eq period u v huv (energyLength_le hp I a) (energyLength_le hq I a) (energyWord I a)

/-- The identical representative principle holds for the actual radius-loss energy. -/
theorem energyLoss_of_value_eq {p q : ℕ} (N : ℕ) (hp : N+6 ≤ p) (hq : N+6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period p) (v : SobolevSpace period q)
    (huv : value period u = value period v) : energyLoss period N hp ρ K u = energyLoss period N hq ρ K v := by
  apply congrArg (weightedMetricLoss ρ (fun I : ExternalWord N => I.1.val) K)
  funext I a
  rw [energyValues_eq_word, energyValues_eq_word]
  exact word_of_value_eq period u v huv (energyLength_le hp I a) (energyLength_le hq I a) (energyWord I a)

/-- Genuine maximal-regularity representatives have exactly the original metric energy and loss almost everywhere in time. -/
theorem maximal_metric_paths {q : ℕ} (N : ℕ) (hN : N+6 ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e)) Filter.atTop (𝓝 U)) :
    ∀ᵐ t ∂timeMeasure T,
      energyNorm period N (by omega : N+6 ≤ (q+1)+1) (R (projIcc 0 T hT t)) (K (projIcc 0 T hT t))
        (reindexMaximalTime period q T U t) = energyPath period N hN T R K e (projIcc 0 T hT t) ∧
      energyLoss period N (by omega : N+6 ≤ (q+1)+1) (R (projIcc 0 T hT t)) (K (projIcc 0 T hT t))
        (reindexMaximalTime period q T U t) = lossPath period N hN T R K e (projIcc 0 T hT t) := by
  filter_upwards [reindexMaximalTime_restriction period T hT e U hU] with t ht
  have hv : value period (reindexMaximalTime period q T U t) = value period (e (projIcc 0 T hT t)) := congrArg (value period) ht
  rw [energyPath_apply, lossPath_apply]
  exact ⟨energyNorm_of_value_eq period N (by omega) hN _ _ _ _ hv,
    energyLoss_of_value_eq period N (by omega) hN _ _ _ _ hv⟩

end EulerEnergyMetricPaths
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual complete Euler forcing estimate in metric-energy variables. -/

noncomputable section

namespace EulerGevreyMetricEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound EulerGevreyNonlinearEstimate

variable (period : ℝ) [Fact (0 < period)]

/-- The complete actual correction forcing has the metric polynomial bound used in the shrinking-radius energy argument. -/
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
    (B0 B1 A0 A2 R : ℝ) (hA2 : 0 ≤ A2)
    (hz : weightedNorm period 6 N ρ z ≤ B0)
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
      sourceConstant B M*R+
      ((sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)+transportConstant period B M*B0)*
        metricAmplification cM)*energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e+
      ((sourceConstant B M*A2*productConstant period 3+transportConstant period B M)*(metricAmplification cM)^2)*
        (energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e)^2+
      ((lossConstant period M*(ρ⁻¹+Rc))*(metricAmplification cM)^2)*
        (B0+energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e)*
        energyLoss period N (by omega : N+6 ≤ s+1) ρ KM e := by
  let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
    (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
  have h := correctionForcing_polynomial period hs KG KG0 κ m c hc hpos N hN ρ Rc M B hρ hRc hM hB
    hbase5 hbase6 hsmall hcoeff hG hG0 L hL C0 K0 C K z e r B0 B1 A0 A2 R hA2 hz hdz hC0 hC hr
  have hM0 : 0 ≤ M := by linarith
  have hP := productConstant_nonneg period 3
  have hb0 : 0 ≤ B0 := (weightedNorm_nonneg period 6 N ρ hρ z).trans hz
  have hb1 : 0 ≤ B1 := (Finset.sum_nonneg (fun i _ =>
    weightedNorm_nonneg period 6 N ρ hρ (derivativeOperator period s i z))).trans hdz
  have ha0 : 0 ≤ A0 := (weightedCoefficient_nonneg period K0 6 N ρ hρ).trans hC0
  have hsf := sourceConstant_nonneg hB hM0
  have htf := transportConstant_nonneg period hB hM0
  have hlf := lossConstant_nonneg period hM0
  have hlin : 0 ≤ sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)+
      transportConstant period B M*B0 := by positivity
  have hquad : 0 ≤ sourceConstant B M*A2*productConstant period 3+transportConstant period B M := by positivity
  exact metric_polynomial_conversion (sourceConstant B M)
    (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)+transportConstant period B M*B0)
    (sourceConstant B M*A2*productConstant period 3+transportConstant period B M)
    (lossConstant period M*(ρ⁻¹+Rc)) R B0 (metricAmplification cM)
    (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e)
    (energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e) (energyLoss period N (by omega : N+6 ≤ s+1) ρ KM e) _
    hlin hquad (mul_nonneg hlf (add_nonneg (inv_nonneg.mpr hρ.le) hRc)) hb0 (metricAmplification_one_le hcM)
    (weightedNorm_nonneg period 6 N ρ hρ e) (weightedLoss_nonneg period 6 N ρ hρ e)
    (energyNorm_nonneg period N (by omega : N+6 ≤ s+1) ρ hρ KM e)
    (weightedNorm_le_energy period N (by omega : N+6 ≤ s+1) ρ hρ KM e cM hcM hKM)
    (weightedLoss_le_energy period N (by omega : N+6 ≤ s+1) ρ hρ KM e cM hcM hKM) h

end EulerGevreyMetricEstimate
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear Bochner forcing is bounded by a continuous metric-energy polynomial, with constants independent of the external cutoff. -/

noncomputable section

namespace EulerCorrectionEnergyBound

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerCorrectionEnergyTime EulerEnergyMetricPaths
  EulerGevreyMetricEstimate EulerGevreyCorrectionBound EulerH6Pressure EulerSobolevGevreyOperators
  EulerSobolevTransportCommutator EulerSobolevTransport EulerH6Nonlinear EulerGevreyMetricComparison EulerTimeLp EulerVolterraConvolution EulerSobolevWordValueIdentity
  EulerRegularizedTopBlocks EulerGevreyOrderZero EulerTimeCorrectionSource EulerWeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A local concrete normed-group instance for the actual Sobolev energy scale. -/
local instance boundTimeGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- A local concrete real normed-space instance for the actual Sobolev energy scale. -/
local instance boundTimeSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The explicit scalar majorant for the genuine seven-term nonlinear metric forcing. -/
def forcingPolynomial (B M B0 B1 A0 A2 residual cM Rc ρ X Y : ℝ) : ℝ :=
  sourceConstant B M*residual+
    ((sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)+transportConstant period B M*B0)*
      metricAmplification cM)*X+
    ((sourceConstant B M*A2*productConstant period 3+transportConstant period B M)*(metricAmplification cM)^2)*X^2+
    ((lossConstant period M*(ρ⁻¹+Rc))*(metricAmplification cM)^2)*(B0+X)*Y

/-- The literal spatial correction array has the actual metric polynomial bound for every valid higher representative. -/
theorem correctionArray_bound {q : ℕ} (hq : 6 ≤ q+1) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (K6 : ∀ t, CoefficientJet period standardDirection 6 (D.metric.coefficient t))
    (N : ℕ) (hN : N+6 ≤ q+1) (τ : Icc (0 : ℝ) T)
    (ρ Rc M B : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hbase5 : (EulerH6Pressure.CoefficientJet.restrict (D.metric.jet τ) 5 (by omega)).pressureConstant D.coercivity ≤ M)
    (hbase6 : (EulerH6Pressure.CoefficientJet.restrict (D.metric.jet τ) 6 hq).pressureConstant D.coercivity ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period (D.metric.jet τ) 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (hG : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period (D.metric.jet τ) r ≤ B)
    (hG0 : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period (K6 τ) r ≤ B)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (V : SobolevSpace period ((q+1)+1))
    (hV : truncateOperator period (q+1) V = e τ)
    (B0 B1 A0 A2 residual : ℝ) (hA2 : 0 ≤ A2)
    (hz : weightedNorm period 6 N ρ (D.approximation τ) ≤ B0)
    (hdz : (∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period (q+1) i (D.approximation τ))) ≤ B1)
    (hC0 : weightedCoefficient period (D.linear.jet τ) 6 N ρ ≤ A0)
    (hC : (∑ i : Fin 3, weightedCoefficient period ((D.quadratic i).jet τ) 6 N ρ) ≤ A2)
    (hr : weightedNorm period 6 N ρ (D.residual τ) ≤ residual)
    (KM : LiftL2 period →L[ℝ] LiftL2 period) (cM : ℝ) (hcM : 0 < cM)
    (hKM : ∀ v, cM^2*‖v‖^2 ≤ ⟪KM v,v⟫_ℝ) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val)
      (correctionArray period hq D K6 N hN e V τ) ≤
      forcingPolynomial period B M B0 B1 A0 A2 residual cM Rc ρ
        (energyNorm period N (by omega : N+6 ≤ (q+1)+1) ρ KM V)
        (energyLoss period N (by omega : N+6 ≤ (q+1)+1) ρ KM V) := by
  have h := correctionForcing_metric period hq (D.metric.jet τ) (K6 τ) D.κ D.direction D.coercivity
    D.coercivity_pos (D.metric_pos τ) N hN ρ Rc M B hρ hRc hM hB hbase5 hbase6 hsmall hcoeff hG hG0
    (velocityComponents D.κ D.direction) (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (D.linear.coefficient τ) (D.linear.jet τ) (fun i => (D.quadratic i).coefficient τ) (fun i => (D.quadratic i).jet τ)
    (D.approximation τ) V (D.residual τ) B0 B1 A0 A2 residual hA2 hz hdz hC0 hC hr KM cM hcM hKM
  simpa only [correctionArray, lowerOrderPath, orderZeroPath, ContinuousMap.coe_mk, CoefficientPath.operatorPath, EulerGevreyPressureTransport.transportPressure, hV, forcingPolynomial] using h

/-- The literal polynomial majorant is continuous along the positive radius and actual continuous metric energies. -/
def forcingBoundPath {q : ℕ} (N : ℕ) (hN : N+6 ≤ q+1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (hR : ∀ t, 0 < R t)
    (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (B M B0 B1 A0 A2 residual cM Rc : ℝ) : C(Icc (0 : ℝ) T, ℝ) := by
  let X := energyPath period N hN T R K e
  let Y := lossPath period N hN T R K e
  refine ⟨fun t => forcingPolynomial period B M B0 B1 A0 A2 residual cM Rc (R t) (X t) (Y t), ?_⟩
  have hi : Continuous (fun t => (R t)⁻¹) := R.continuous.inv₀ (fun t => (hR t).ne')
  unfold forcingPolynomial
  fun_prop

/-- The actual constructed full-order Bochner forcing obeys the continuous spatial majorant almost everywhere. -/
theorem weightedCorrectionForcing_bound {q : ℕ} (hq : 6 ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (hGc : Continuous (fun t => (D.metric.coefficient t).operator))
    (K6 : ∀ t, CoefficientJet period standardDirection 6 (D.metric.coefficient t))
    (N : ℕ) (hN : N+6 ≤ q+1) (R : C(Icc (0 : ℝ) T, ℝ)) (hR : ∀ t, 0 < R t)
    (Rc M B : ℝ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hbase5 : ∀ t, (EulerH6Pressure.CoefficientJet.restrict (D.metric.jet t) 5 (by omega)).pressureConstant D.coercivity ≤ M)
    (hbase6 : ∀ t, (EulerH6Pressure.CoefficientJet.restrict (D.metric.jet t) 6 hq).pressureConstant D.coercivity ≤ M)
    (hsmall : ∀ t, 4*M*(R t*Rc) ≤ 1)
    (hcoeff : ∀ t l, 1 ≤ l → l ≤ N → coefficientBlock period (D.metric.jet t) 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (hG : ∀ t r, r ≤ 6 → EulerJetProductBounds.boundLevel period (D.metric.jet t) r ≤ B)
    (hG0 : ∀ t r, r ≤ 6 → EulerJetProductBounds.boundLevel period (K6 t) r ≤ B)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e)) Filter.atTop (𝓝 U))
    (B0 B1 A0 A2 residual : ℝ) (hA2 : 0 ≤ A2)
    (hz : ∀ t, weightedNorm period 6 N (R t) (D.approximation t) ≤ B0)
    (hdz : ∀ t, (∑ i : Fin 4, weightedNorm period 6 N (R t) (derivativeOperator period (q+1) i (D.approximation t))) ≤ B1)
    (hC0 : ∀ t, weightedCoefficient period (D.linear.jet t) 6 N (R t) ≤ A0)
    (hC : ∀ t, (∑ i : Fin 3, weightedCoefficient period ((D.quadratic i).jet t) 6 N (R t)) ≤ A2)
    (hr : ∀ t, weightedNorm period 6 N (R t) (D.residual t) ≤ residual)
    (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period)) (cM : ℝ) (hcM : 0 < cM)
    (hKM : ∀ t v, cM^2*‖v‖^2 ≤ ⟪K t v,v⟫_ℝ) :
    (weightedCorrectionForcing period hq T hT D hGc N hN R e U : ℝ → ℝ) ≤ᵐ[timeMeasure T]
      extendPath T hT (forcingBoundPath period N hN T R hR K e B M B0 B1 A0 A2 residual cM Rc) := by
  filter_upwards [weightedCorrectionForcing_ae period hq T hT D hGc K6 N hN R e U hU,
    reindexMaximalTime_restriction period T hT e U hU,
    maximal_metric_paths period N hN T hT R K e U hU] with t hforce hv hmetric
  let τ := projIcc 0 T hT t
  have h := correctionArray_bound period hq D K6 N hN τ (R τ) Rc M B (hR τ) hRc hM hB
    (hbase5 τ) (hbase6 τ) (hsmall τ) (hcoeff τ) (hG τ) (hG0 τ) e
    (reindexMaximalTime period q T U t) hv B0 B1 A0 A2 residual hA2 (hz τ) (hdz τ) (hC0 τ) (hC τ) (hr τ)
    (K τ) cM hcM (hKM τ)
  rw [hmetric.1, hmetric.2] at h
  exact hforce.le.trans h

end EulerCorrectionEnergyBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual metric-energy growth coefficients bounded uniformly for artificial viscosities at most one. -/

noncomputable section

namespace EulerGevreyGrowthCoefficient

open EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolevSpace
  EulerCylinderViscousEnergy EulerWeightedCylinderEnergy EulerGevreyMetricEstimate
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The viscosity-uniform constant part of the actual metric growth coefficient. -/
def growthBase (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period) (c : ℝ) : ℝ :=
  (‖K'‖+2*heatEnergyConstant period K c)/(2*c^2)

/-- The exact slope of the actual metric growth coefficient with respect to the velocity bound. -/
def growthSlope (K : SmoothCoefficient period) (κ : ℝ) (m : Vector3) (c : ℝ) : ℝ :=
  (K.firstBound : ℝ)*(|κ|+‖m‖)/(2*c^2)

theorem growthBase_nonneg (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period) (c : ℝ) :
    0 ≤ growthBase period K K' c := by
  unfold growthBase heatEnergyConstant
  positivity

omit [Fact (0 < period)] in
theorem growthSlope_nonneg (K : SmoothCoefficient period) (κ : ℝ) (m : Vector3) (c : ℝ) :
    0 ≤ growthSlope period K κ m c := by
  unfold growthSlope
  positivity

/-- Artificial viscosity contributes no unbounded constant to the actual energy estimate as it tends to zero. -/
theorem viscousGrowth_uniform (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (κ : ℝ) (m : Vector3) (c ν : ℝ) (B : NNReal) (hν : ν ≤ 1) :
    viscousGrowthCoefficient period K K' κ m c ν B ≤ growthBase period K K' c+growthSlope period K κ m c*B := by
  have hheat : 0 ≤ heatEnergyConstant period K c := by unfold heatEnergyConstant; positivity
  have hv := mul_le_mul_of_nonneg_right hν hheat
  have hn : ‖K'‖+2*transportEnergyConstant period K κ m B+2*ν*heatEnergyConstant period K c ≤
      ‖K'‖+2*transportEnergyConstant period K κ m B+2*heatEnergyConstant period K c := by nlinarith only [hv]
  have h := div_le_div_of_nonneg_right hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg c))
  exact h.trans_eq (by unfold growthBase growthSlope transportEnergyConstant; ring)

/-- The chosen genuine pointwise velocity bound depends continuously on the actual metric energy. -/
theorem metricVelocityBound_continuous (c B : ℝ) : Continuous (metricVelocityBound period c B) := by
  exact continuous_real_toNNReal.comp
    (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))

/-- Its NNReal coercion is exactly the intended positive metric-energy majorant. -/
theorem metricVelocityBound_coe (c B X : ℝ) (hc : 0 < c) (hB : 0 ≤ B) (hX : 0 ≤ X) :
    (metricVelocityBound period c B X : ℝ) = sobolevEmbeddingConstant period 6*(B+metricAmplification c*X) := by
  exact Real.coe_toNNReal _ (mul_nonneg (sobolevEmbeddingConstant_nonneg period 6)
    (add_nonneg hB (mul_nonneg (le_trans zero_le_one (metricAmplification_one_le hc)) hX)))

/-- The actual energy growth coefficient is affine in the metric error energy, uniformly for 0<ν≤1. -/
theorem viscousGrowth_metric (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (κ : ℝ) (m : Vector3) (c ν B X : ℝ) (hc : 0 < c) (hν : ν ≤ 1) (hB : 0 ≤ B) (hX : 0 ≤ X) :
    viscousGrowthCoefficient period K K' κ m c ν (metricVelocityBound period c B X) ≤
      growthBase period K K' c+growthSlope period K κ m c*sobolevEmbeddingConstant period 6*B+
        (growthSlope period K κ m c*sobolevEmbeddingConstant period 6*metricAmplification c)*X := by
  have h := viscousGrowth_uniform period K K' κ m c ν (metricVelocityBound period c B X) hν
  rw [metricVelocityBound_coe period c B X hc hB hX] at h
  exact h.trans_eq (by ring)

/-- One positive constant absorbs every derived scalar growth coefficient while preserving the signed radius term. -/
theorem absorb_scalar_coefficients (g0 g1 f0 f1 f2 d r X Y B R C : ℝ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hC : 1+g0+g1+f0+f1+f2+d ≤ C) (b : ℝ) :
    (g0+g1*X)*X+b*Y+(f0*r+f1*X+f2*X^2+d*R*(B+X)*Y) ≤
      C*(X+X^2+r)+(b+C*R*(B+X))*Y := by
  have hc0 : f0 ≤ C := by linarith
  have hc1 : g0+f1 ≤ C := by linarith
  have hc2 : g1+f2 ≤ C := by linarith
  have hcd : d ≤ C := by linarith
  have h0 := mul_le_mul_of_nonneg_right hc0 hr
  have h1 := mul_le_mul_of_nonneg_right hc1 hX
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg X)
  have h3 := mul_le_mul_of_nonneg_right hcd (mul_nonneg (mul_nonneg hR (add_nonneg hB hX)) hY)
  nlinarith only [h0,h1,h2,h3]

end EulerGevreyGrowthCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed continuous majorants for metric growth; no time continuity of arbitrary bound witnesses is required. -/

noncomputable section

namespace EulerGevreyGrowthCoefficient

open EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolevSpace
  EulerCylinderViscousEnergy EulerWeightedCylinderEnergy EulerGevreyMetricEstimate

/-- A fixed bound for the metric derivative and viscosity contribution. -/
def growthBudgetBase (c D L : ℝ) : ℝ := (D+4*L^2/c^2)/(2*c^2)

/-- A fixed bound for the velocity-dependent metric transport slope. -/
def growthBudgetSlope (c L : ℝ) : ℝ := 2*L/(2*c^2)

variable (period : ℝ) [Fact (0 < period)]

/-- Uniform actual coefficient bounds control the constant growth term. -/
theorem growthBase_budget (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (c D L : ℝ) (hD : ‖K'‖ ≤ D) (hL : (K.firstBound : ℝ) ≤ L) :
    growthBase period K K' c ≤ growthBudgetBase c D L := by
  have hsq : (K.firstBound : ℝ)^2 ≤ L^2 := by nlinarith [K.firstBound.coe_nonneg]
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg c)
  unfold growthBase growthBudgetBase heatEnergyConstant
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sq_nonneg c))
  calc
    _ = ‖K'‖+4*(K.firstBound : ℝ)^2/c^2 := by ring
    _ ≤ _ := add_le_add hD hh

omit [Fact (0 < period)] in
/-- The actual transport metric slope has a uniform bound for the permitted lifted directions. -/
theorem growthSlope_budget (K : SmoothCoefficient period) (κ : ℝ) (m : Vector3)
    (c L : ℝ) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1) (hL : (K.firstBound : ℝ) ≤ L) :
    growthSlope period K κ m c ≤ growthBudgetSlope c L := by
  have hL0 : 0 ≤ L := K.firstBound.coe_nonneg.trans hL
  have h := mul_le_mul hL (add_le_add hκ hm) (add_nonneg (abs_nonneg κ) (norm_nonneg m)) hL0
  unfold growthSlope growthBudgetSlope
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sq_nonneg c))
  nlinarith only [h]

/-- Uniform actual coefficient budgets majorize the complete viscous growth coefficient. -/
theorem viscousGrowth_budget (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (κ : ℝ) (m : Vector3) (c ν D L : ℝ) (B : NNReal)
    (hν : ν ≤ 1) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (hD : ‖K'‖ ≤ D) (hL : (K.firstBound : ℝ) ≤ L) :
    viscousGrowthCoefficient period K K' κ m c ν B ≤ growthBudgetBase c D L+growthBudgetSlope c L*B :=
  (viscousGrowth_uniform period K K' κ m c ν B hν).trans
    (add_le_add (growthBase_budget period K K' c D L hD hL)
      (mul_le_mul_of_nonneg_right (growthSlope_budget period K κ m c L hκ hm hL) B.coe_nonneg))

/-- The metric PDE growth is bounded by a fixed affine function of the actual metric energy. -/
theorem viscousGrowth_fixed_metric (K : SmoothCoefficient period) (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (κ : ℝ) (m : Vector3) (c ν D L B X : ℝ) (hc : 0 < c)
    (hν : ν ≤ 1) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (hD : ‖K'‖ ≤ D) (hL : (K.firstBound : ℝ) ≤ L) (hB : 0 ≤ B) (hX : 0 ≤ X) :
    viscousGrowthCoefficient period K K' κ m c ν (metricVelocityBound period c B X) ≤
      growthBudgetBase c D L+growthBudgetSlope c L*sobolevEmbeddingConstant period 6*B+
        (growthBudgetSlope c L*sobolevEmbeddingConstant period 6*metricAmplification c)*X := by
  have h := viscousGrowth_budget period K K' κ m c ν D L (metricVelocityBound period c B X) hν hκ hm hD hL
  rw [metricVelocityBound_coe period c B X hc hB hX] at h
  exact h.trans_eq (by ring)

end EulerGevreyGrowthCoefficient
end
end EulerChunkUnit

section EulerChunkUnit

/-! One explicit cutoff-independent scalar constant absorbs the actual metric growth and nonlinear forcing coefficients. -/

noncomputable section

namespace EulerNonlinearEnergyConstants

open EulerCorrectionEnergyBound EulerGevreyCorrectionBound EulerGevreyMetricEstimate
  EulerGevreyGrowthCoefficient EulerH6Nonlinear

variable (period : ℝ) [Fact (0 < period)]

/-- The fixed coefficient of the metric-linear part of the actual nonlinear forcing. -/
def linearCoefficient (B M B0 B1 A0 A2 c : ℝ) : ℝ :=
  (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*B0)+
    transportConstant period B M*B0)*metricAmplification c

/-- The fixed coefficient of the metric-quadratic part of the actual nonlinear forcing. -/
def quadraticCoefficient (B M A2 c : ℝ) : ℝ :=
  (sourceConstant B M*A2*productConstant period 3+transportConstant period B M)*(metricAmplification c)^2

/-- The fixed coefficient of the single derivative-loss factor in the actual nonlinear forcing. -/
def lossCoefficient (M c : ℝ) : ℝ := lossConstant period M*(metricAmplification c)^2

/-- One explicit constant independent of the external cutoff controls all actual scalar energy coefficients. -/
def energyConstant (g0 g1 k B M B0 B1 A0 A2 c : ℝ) : ℝ :=
  1+g0+g1+k*sourceConstant B M+k*linearCoefficient period B M B0 B1 A0 A2 c+
    k*quadraticCoefficient period B M A2 c+k*lossCoefficient period M c

/-- The three actual nonlinear forcing coefficients are nonnegative under their genuine norm budgets. -/
theorem coefficients_nonneg (B M B0 B1 A0 A2 c : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hc : 0 < c) :
    0 ≤ linearCoefficient period B M B0 B1 A0 A2 c ∧
      0 ≤ quadraticCoefficient period B M A2 c ∧ 0 ≤ lossCoefficient period M c := by
  have hs := sourceConstant_nonneg hB hM
  have ht := transportConstant_nonneg period hB hM
  have hl := lossConstant_nonneg period hM
  have hp := productConstant_nonneg period 3
  have hm : 0 ≤ metricAmplification c := (by norm_num : (0 : ℝ) ≤ 1).trans (metricAmplification_one_le hc)
  unfold linearCoefficient quadraticCoefficient lossCoefficient
  constructor
  · positivity
  constructor <;> positivity

/-- The actual combined energy constant is strictly positive. -/
theorem energyConstant_pos (g0 g1 k B M B0 B1 A0 A2 c : ℝ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hk : 0 ≤ k) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hc : 0 < c) :
    0 < energyConstant period g0 g1 k B M B0 B1 A0 A2 c := by
  obtain ⟨hl,hq,hd⟩ := coefficients_nonneg period B M B0 B1 A0 A2 c hB hM hB0 hB1 hA0 hA2 hc
  have hs := sourceConstant_nonneg hB hM
  unfold energyConstant
  positivity

/-- The actual polynomial energy right-hand side has precisely the source's shrinking-radius form with the explicit constant. -/
theorem actual_scalar_bound (g0 g1 k B M B0 B1 A0 A2 c Rc ρ residual X Y b : ℝ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hk : 0 ≤ k) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hc : 0 < c)
    (hRc : 0 ≤ Rc) (hρ : 0 < ρ) (hr : 0 ≤ residual) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let C := energyConstant period g0 g1 k B M B0 B1 A0 A2 c
    (g0+g1*X)*X+b*Y+k*forcingPolynomial period B M B0 B1 A0 A2 residual c Rc ρ X Y ≤
      C*(X+X^2+residual)+(b+C*(ρ⁻¹+Rc)*(B0+X))*Y := by
  obtain ⟨hl,hq,hd⟩ := coefficients_nonneg period B M B0 B1 A0 A2 c hB hM hB0 hB1 hA0 hA2 hc
  have hs := sourceConstant_nonneg hB hM
  have h := absorb_scalar_coefficients g0 g1 (k*sourceConstant B M)
    (k*linearCoefficient period B M B0 B1 A0 A2 c) (k*quadraticCoefficient period B M A2 c)
    (k*lossCoefficient period M c) residual X Y B0 (ρ⁻¹+Rc)
    (energyConstant period g0 g1 k B M B0 B1 A0 A2 c)
    hg0 hg1 (mul_nonneg hk hs) (mul_nonneg hk hl) (mul_nonneg hk hq) (mul_nonneg hk hd)
    hr hX hY hB0 (add_nonneg (inv_nonneg.mpr hρ.le) hRc) (le_refl _) b
  calc
    _ = (g0+g1*X)*X+b*Y+((k*sourceConstant B M)*residual+
        (k*linearCoefficient period B M B0 B1 A0 A2 c)*X+
        (k*quadraticCoefficient period B M A2 c)*X^2+(k*lossCoefficient period M c)*(ρ⁻¹+Rc)*(B0+X)*Y) := by
      unfold forcingPolynomial linearCoefficient quadraticCoefficient lossCoefficient
      ring
    _ ≤ _ := h

end EulerNonlinearEnergyConstants
end
end EulerChunkUnit

section EulerChunkUnit

/-! Concrete coefficient and background budgets for the actual nonlinear correction energy theorem. -/

noncomputable section

namespace EulerCorrectionEnergyData

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerCorrectionEnergyTime EulerCorrectionEnergyBound
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerGevreyGrowthCoefficient EulerGevreyRestriction
  EulerH6Pressure EulerSobolevGevreyOperators EulerRegularizedMetricPaths EulerNonlinearEnergyConstants
  EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual derivative and residual norm budgets at the chosen cutoff; no energy or nonlinear forcing estimate is assumed. -/
structure SpatialBudget {q : ℕ} {T : ℝ} (hq : 6 ≤ q+1)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T)) (N : ℕ) (R : C(Icc (0 : ℝ) T, ℝ)) where
  /-- Coefficient derivative radius. -/
  Rc : ℝ
  /-- Proven fixed-base pressure inverse bound. -/
  M : ℝ
  /-- Base coefficient derivative bound. -/
  B : ℝ
  /-- Background velocity norm bound. -/
  B0 : ℝ
  /-- Background derivative norm bound. -/
  B1 : ℝ
  /-- Linear coefficient norm bound. -/
  A0 : ℝ
  /-- Quadratic coefficient norm bound. -/
  A2 : ℝ
  /-- Approximate-equation residual norm bound. -/
  residual : ℝ
  /-- The coefficient radius is nonnegative. -/
  Rc_nonneg : 0 ≤ Rc
  /-- The pressure bound is at least one. -/
  M_one_le : 1 ≤ M
  /-- The base coefficient budget is nonnegative. -/
  B_nonneg : 0 ≤ B
  /-- The background budget is nonnegative. -/
  B0_nonneg : 0 ≤ B0
  /-- The background derivative budget is nonnegative. -/
  B1_nonneg : 0 ≤ B1
  /-- The linear budget is nonnegative. -/
  A0_nonneg : 0 ≤ A0
  /-- The quadratic budget is nonnegative. -/
  A2_nonneg : 0 ≤ A2
  /-- The residual budget is strictly positive. -/
  residual_pos : 0 < residual
  /-- The actual radius stays positive. -/
  radius_pos : ∀ t, 0 < R t
  /-- The actual H⁵ projected inverse has the fixed bound. -/
  inverse_five : ∀ t, (EulerH6Pressure.CoefficientJet.restrict (D.metric.jet t) 5 (by omega)).pressureConstant D.coercivity ≤ M
  /-- The actual H⁶ projected inverse has the fixed bound. -/
  inverse_six : ∀ t, (EulerH6Pressure.CoefficientJet.restrict (D.metric.jet t) 6 hq).pressureConstant D.coercivity ≤ M
  /-- The coefficient series is in the proved inverse absorption regime. -/
  radius_small : ∀ t, 4*M*(R t*Rc) ≤ 1
  /-- Actual higher coefficient derivatives satisfy the factorial estimate. -/
  metric_derivatives : ∀ t l, 1 ≤ l → l ≤ N → coefficientBlock period (D.metric.jet t) 6 l ≤ Rc^l*(l.factorial : ℝ)^2
  /-- Actual base coefficient derivatives satisfy the fixed budget. -/
  metric_base : ∀ t r, r ≤ 6 → EulerJetProductBounds.boundLevel period (D.metric.jet t) r ≤ B
  /-- The actual approximate velocity has the background norm budget. -/
  background : ∀ t, weightedNorm period 6 N (R t) (D.approximation t) ≤ B0
  /-- The actual approximate velocity derivatives have the background derivative budget. -/
  background_derivative : ∀ t, (∑ i : Fin 4, weightedNorm period 6 N (R t) (derivativeOperator period (q+1) i (D.approximation t))) ≤ B1
  /-- Actual linear multiplier derivatives have the linear budget. -/
  linear : ∀ t, weightedCoefficient period (D.linear.jet t) 6 N (R t) ≤ A0
  /-- Actual quadratic multiplier derivatives have the quadratic budget. -/
  quadratic : ∀ t, (∑ i : Fin 3, weightedCoefficient period ((D.quadratic i).jet t) 6 N (R t)) ≤ A2
  /-- The literal approximate-equation residual has the residual budget. -/
  residual_bound : ∀ t, weightedNorm period 6 N (R t) (D.residual t) ≤ residual

/-- An actual inverse metric and its uniform first spatial and time derivative budgets. -/
structure MetricBudget {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T)) where
  /-- Actual spatial inverse metric at each time. -/
  metric : Icc (0 : ℝ) T → SmoothCoefficient period
  /-- Its actual L² multiplier path is continuous. -/
  continuous : Continuous (fun t => (metric t).operator)
  /-- Actual time derivative of the L² metric operator. -/
  derivative : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period)
  /-- The stated time derivative is the genuine derivative at every interior time. -/
  hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath T hT (metricOperatorPath period T metric continuous))
    (extendPath T hT derivative t) t
  /-- Positive square-root coercivity constant. -/
  c : ℝ
  /-- Strict metric coercivity. -/
  c_pos : 0 < c
  /-- Pointwise symmetry of the actual metric. -/
  symmetric : ∀ t x v w, ⟪(metric t).coefficient x v,w⟫_ℝ = ⟪v,(metric t).coefficient x w⟫_ℝ
  /-- Pointwise positive lower bound for the actual metric. -/
  coercive : ∀ t x v, c^2*‖v‖^2 ≤ ⟪(metric t).coefficient x v,v⟫_ℝ
  /-- The actual metric inverts the coefficient in the pressure equation. -/
  inverse : ∀ t x v, (metric t).coefficient x ((D.metric.coefficient t).coefficient x v) = v
  /-- Uniform metric multiplier bound. -/
  bound : ℝ
  /-- Uniform first spatial derivative bound. -/
  first : ℝ
  /-- Uniform time derivative operator bound. -/
  time : ℝ
  /-- The multiplier budget is nonnegative. -/
  bound_nonneg : 0 ≤ bound
  /-- The spatial derivative budget is nonnegative. -/
  first_nonneg : 0 ≤ first
  /-- The time derivative budget is nonnegative. -/
  time_nonneg : 0 ≤ time
  /-- The actual multiplier witness is bounded uniformly. -/
  bound_le : ∀ t, ((metric t).bound : ℝ) ≤ bound
  /-- The actual first derivative witness is bounded uniformly. -/
  first_le : ∀ t, ((metric t).firstBound : ℝ) ≤ first
  /-- The actual time derivative is bounded uniformly. -/
  time_le : ∀ t, ‖derivative t‖ ≤ time

/-- The canonical genuine base-order coefficient jet. -/
def baseMetricJet {q : ℕ} (hq : 6 ≤ q+1) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T)) (t : Icc (0 : ℝ) T) :
    CoefficientJet period standardDirection 6 (D.metric.coefficient t) :=
  EulerH6Pressure.CoefficientJet.restrict (D.metric.jet t) 6 hq

/-- The actual metric budget determines its concrete continuous L² multiplier path. -/
def MetricBudget.operatorPath {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} (K : MetricBudget period T hT D) :
    C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period) := metricOperatorPath period T K.metric K.continuous

/-- The actual metric operator is coercive with the same pointwise constant. -/
theorem MetricBudget.operator_coercive {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} (K : MetricBudget period T hT D)
    (t : Icc (0 : ℝ) T) (v : LiftL2 period) : K.c^2*‖v‖^2 ≤ ⟪K.operatorPath period t v,v⟫_ℝ :=
  EulerLiftedPressure.coefficientOperator_coercive (K.metric t).coefficient (K.metric t).measurable
    (K.metric t).bound (K.metric t).norm_bound (K.c^2) (K.coercive t) v

/-- The actual canonical base jet inherits the given derivative budget. -/
theorem SpatialBudget.base_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (t : Icc (0 : ℝ) T) (r : ℕ) (hr : r ≤ 6) :
    EulerJetProductBounds.boundLevel period (baseMetricJet period hq D t) r ≤ S.B := by
  change EulerJetProductBounds.boundLevel period (EulerH6Pressure.CoefficientJet.restrict (D.metric.jet t) 6 hq) r ≤ S.B
  rw [EulerH6Pressure.coefficient_restrict_level period (D.metric.jet t) hq hr]
  exact S.metric_base t r hr

/-- The fixed constant part of the actual metric-growth majorant. -/
def MetricBudget.growth0 {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} (K : MetricBudget period T hT D) (B0 : ℝ) : ℝ :=
  growthBudgetBase K.c K.time K.first + growthBudgetSlope K.c K.first*sobolevEmbeddingConstant period 6*B0

/-- The fixed linear part of the actual metric-growth majorant. -/
def MetricBudget.growth1 {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} (K : MetricBudget period T hT D) : ℝ :=
  growthBudgetSlope K.c K.first*sobolevEmbeddingConstant period 6*metricAmplification K.c

/-- The fixed coefficient multiplying the actual forcing norm. -/
def MetricBudget.multiplier {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} (K : MetricBudget period T hT D) : ℝ := K.bound/K.c

/-- All fixed metric-growth and forcing coefficients are nonnegative. -/
theorem MetricBudget.constants_nonneg {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} (K : MetricBudget period T hT D) (B0 : ℝ) (hB0 : 0 ≤ B0) :
    0 ≤ K.growth0 period B0 ∧ 0 ≤ K.growth1 period ∧ 0 ≤ K.multiplier := by
  have he := sobolevEmbeddingConstant_nonneg period 6
  have hm : 0 ≤ metricAmplification K.c := (by norm_num : (0 : ℝ) ≤ 1).trans (metricAmplification_one_le K.c_pos)
  have ht := K.time_nonneg
  have hl := K.first_nonneg
  have hk := K.bound_nonneg
  have hc := K.c_pos.le
  unfold MetricBudget.growth0 MetricBudget.growth1 MetricBudget.multiplier growthBudgetBase growthBudgetSlope
  constructor
  · positivity
  constructor <;> positivity

end EulerCorrectionEnergyData
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong Bochner energy passage on every genuine subinterval of the original time interval. -/

noncomputable section

namespace EulerTimeLpSubinterval

open MeasureTheory Set InnerProductSpace EulerTimeLp EulerVolterraConvolution EulerTimeLpPairing
open scoped Topology

/-- Restrict a genuine scalar L² coefficient to a measurable closed time subinterval. -/
def subintervalWeight (T s t : ℝ) (c : TimeLp T ℝ) : TimeLp T ℝ :=
  (MemLp.indicator measurableSet_Icc (Lp.memLp c)).toLp ((Icc s t).indicator c)

/-- The subinterval coefficient has its actual indicator representative. -/
theorem subintervalWeight_ae (T s t : ℝ) (c : TimeLp T ℝ) :
    subintervalWeight T s t c =ᵐ[timeMeasure T] (Icc s t).indicator c :=
  MemLp.coeFn_toLp _

/-- A subinterval pairing is exactly the integral of the actual forcing over that subinterval. -/
theorem subinterval_inner_eq (T s t : ℝ) (c f : TimeLp T ℝ) :
    ⟪subintervalWeight T s t c, f⟫_ℝ = ∫ r in Icc s t, c r * f r ∂timeMeasure T := by
  rw [inner_eq_integral]
  calc
    _ = ∫ r, (Icc s t).indicator (fun r => c r * f r) r ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [subintervalWeight_ae T s t c] with r hr
      rw [hr]
      by_cases h : r ∈ Icc s t <;> simp [h]
    _ = _ := integral_indicator measurableSet_Icc

/-- For actual continuous paths a subinterval pairing is the ordinary interval integral. -/
theorem subinterval_path_inner (T : ℝ) (hT : 0 ≤ T) (s t : ℝ)
    (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (a b : C(Icc (0 : ℝ) T, ℝ)) :
    ⟪subintervalWeight T s t (pathLp T hT a), pathLp T hT b⟫_ℝ =
      ∫ r in s..t, extendPath T hT a r * extendPath T hT b r := by
  rw [subinterval_inner_eq]
  have he : (∫ r in Icc s t, pathLp T hT a r * pathLp T hT b r ∂timeMeasure T) =
      ∫ r in Icc s t, extendPath T hT a r * extendPath T hT b r ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_of_ae (pathLp_ae T hT a)),
      (ae_restrict_of_ae (pathLp_ae T hT b))] with r ha hb
    rw [ha, hb]
  rw [he]
  have hsub : Icc s t ⊆ Icc (0 : ℝ) T := fun _ hr => ⟨h0s.trans hr.1, hr.2.trans htT⟩
  change (∫ r, extendPath T hT a r * extendPath T hT b r ∂(volume.restrict (Icc 0 T)).restrict (Icc s t)) = _
  rw [Measure.restrict_restrict_of_subset hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hst]

/-- Uniform scalar path limits preserve every signed subinterval integral. -/
theorem subinterval_path_tendsto (T : ℝ) (hT : 0 ≤ T) (s t : ℝ)
    (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (a : C(Icc (0 : ℝ) T, ℝ))
    (X : ℕ → C(Icc (0 : ℝ) T, ℝ)) (x : C(Icc (0 : ℝ) T, ℝ))
    (hX : Filter.Tendsto X Filter.atTop (𝓝 x)) :
    Filter.Tendsto (fun n => ∫ r in s..t, extendPath T hT a r * extendPath T hT (X n) r)
      Filter.atTop (𝓝 (∫ r in s..t, extendPath T hT a r * extendPath T hT x r)) := by
  have h : Filter.Tendsto (fun n => ⟪subintervalWeight T s t (pathLp T hT a), pathLp T hT (X n)⟫_ℝ)
      Filter.atTop (𝓝 ⟪subintervalWeight T s t (pathLp T hT a), pathLp T hT x⟫_ℝ) :=
    Filter.Tendsto.inner tendsto_const_nhds (pathLp_tendsto T hT X x hX)
  simpa only [subinterval_path_inner T hT s t h0s hst htT] using h

/-- Strong L² time limits preserve every actual signed subinterval forcing integral. -/
theorem subinterval_forcing_tendsto (T s t : ℝ) (c : TimeLp T ℝ)
    (F : ℕ → TimeLp T ℝ) (f : TimeLp T ℝ) (hF : Filter.Tendsto F Filter.atTop (𝓝 f)) :
    Filter.Tendsto (fun n => ∫ r in Icc s t, c r * F n r ∂timeMeasure T) Filter.atTop
      (𝓝 (∫ r in Icc s t, c r * f r ∂timeMeasure T)) := by
  have h : Filter.Tendsto (fun n => ⟪subintervalWeight T s t c, F n⟫_ℝ) Filter.atTop
      (𝓝 ⟪subintervalWeight T s t c, f⟫_ℝ) := Filter.Tendsto.inner tendsto_const_nhds hF
  simpa only [subinterval_inner_eq] using h

/-- Actual integral energy bounds pass to limits on each subinterval, with the radius term retaining its sign. -/
theorem integral_energy_subinterval_limit (T : ℝ) (hT : 0 ≤ T) (s t : ℝ)
    (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (a b : C(Icc (0 : ℝ) T, ℝ)) (c : TimeLp T ℝ)
    (X Y : ℕ → C(Icc (0 : ℝ) T, ℝ)) (F : ℕ → TimeLp T ℝ)
    (x y : C(Icc (0 : ℝ) T, ℝ)) (f : TimeLp T ℝ)
    (hX : Filter.Tendsto X Filter.atTop (𝓝 x)) (hY : Filter.Tendsto Y Filter.atTop (𝓝 y))
    (hF : Filter.Tendsto F Filter.atTop (𝓝 f))
    (henergy : ∀ n, X n ⟨t, h0s.trans hst, htT⟩ - X n ⟨s, h0s, hst.trans htT⟩ ≤
      (∫ r in s..t, extendPath T hT a r * extendPath T hT (X n) r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT (Y n) r) +
      ∫ r in Icc s t, c r * F n r ∂timeMeasure T) :
    x ⟨t, h0s.trans hst, htT⟩ - x ⟨s, h0s, hst.trans htT⟩ ≤
      (∫ r in s..t, extendPath T hT a r * extendPath T hT x r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT y r) +
      ∫ r in Icc s t, c r * f r ∂timeMeasure T := by
  have ht := (continuous_eval_const (⟨t, h0s.trans hst, htT⟩ : Icc (0 : ℝ) T)).continuousAt.tendsto.comp hX
  have hs := (continuous_eval_const (⟨s, h0s, hst.trans htT⟩ : Icc (0 : ℝ) T)).continuousAt.tendsto.comp hX
  exact le_of_tendsto_of_tendsto' (ht.sub hs)
    (((subinterval_path_tendsto T hT s t h0s hst htT a X x hX).add
      (subinterval_path_tendsto T hT s t h0s hst htT b Y y hY)).add
      (subinterval_forcing_tendsto T s t c F f hF)) henergy

end EulerTimeLpSubinterval
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact signed Gevrey integral energy for actual finite-Sobolev viscous solutions. -/

noncomputable section

namespace EulerWeightedSobolevEnergy

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace EulerMetricEnergyEvolution
  EulerMetricHeatEnergy EulerFiniteMetricEnergy EulerCylinderViscousEnergy EulerWeightedRootLimit
  EulerPacketWeights EulerWeightedEnergy EulerWeightedCylinderEnergy EulerSobolevMetricTransport
  EulerSobolevViscousEnergy
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The finite Gevrey-weighted integral energy inequality derived from the actual viscous PDE.
The signed radius term is retained exactly, and no differentiability of the unregularized norm is assumed. -/
theorem weighted_sobolev_energy_integral {α β : Type*} [Fintype α] [Fintype β] {q : ℕ} (hq : 3 ≤ q)
    (order : α → ℕ) (ρ ρ' : ℝ → ℝ)
    (κ : ℝ) (m : Vector3) (K G : ℝ → SmoothCoefficient period)
    (e : α → β → ℝ → SobolevSpace period 2) (e' p forcing : α → β → ℝ → LiftL2 period)
    (z : ℝ → SobolevSpace period q)
    (s t c ν : ℝ) (K' : ℝ → LiftL2 period →L[ℝ] LiftL2 period) (B : ℝ → ℝ≥0)
    (hst : s ≤ t) (hc : 0 < c) (hν : 0 ≤ ν)
    (hρc : ContinuousOn ρ (Icc s t)) (hρpos : ∀ u ∈ Icc s t, 0 < ρ u)
    (hρd : ∀ u ∈ Ioo s t, HasDerivAt ρ (ρ' u) u)
    (hKc : ContinuousOn (fun u => (K u).operator) (Icc s t))
    (hec : ∀ i j, ContinuousOn (fun u => value period (e i j u)) (Icc s t))
    (hKt : ∀ u ∈ Ioo s t, HasDerivAt (fun v => (K v).operator) (K' u) u)
    (het : ∀ i j u, u ∈ Ioo s t → HasDerivAt (fun v => value period (e i j v)) (e' i j u) u)
    (hsym : ∀ u ∈ Ioo s t, ∀ x v w,
      ⟪(K u).coefficient x v, w⟫_ℝ = ⟪v, (K u).coefficient x w⟫_ℝ)
    (hpos : ∀ u ∈ Icc s t, ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K u).coefficient x v, v⟫_ℝ)
    (hKG : ∀ u ∈ Ioo s t, ∀ x v, (K u).coefficient x ((G u).coefficient x v) = v)
    (hediv : ∀ i j u, u ∈ Ioo s t → value period (e i j u) ∈ divergenceFreeSpace period κ m)
    (hp : ∀ i j u, u ∈ Ioo s t → p i j u ∈ gradientSpace period κ m)
    (hz : ∀ u ∈ Ioo s t, value period (z u) ∈ divergenceFreeSpace period κ m)
    (hzB : ∀ u ∈ Ioo s t, ∀ᵐ x ∂liftMeasure period, ‖value period (z u) x‖ ≤ B u)
    (heq : ∀ i j u, u ∈ Ioo s t → e' i j u +
      transportOperator period hq κ m (z u) (restrictOperator period (by norm_num : 1 ≤ 2) (e i j u)) +
        (G u).operator (p i j u) = forcing i j u + ν • jetLaplacian period (toJet period (e i j u)))
    (hAint : ∀ i, IntegrableOn (fun u => weight (ρ u) (order i) *
        viscousGrowthCoefficient period (K u) (K' u) κ m c ν (B u) +
      (ρ' u / ρ u) * (order i : ℝ) * weight (ρ u) (order i)) (Icc s t))
    (hFint : ∀ i, IntegrableOn (fun u => weight (ρ u) (order i) *
      ((((K u).bound : ℝ) / c) * familyNorm (fun j => forcing i j u))) (Icc s t)) :
    weightedMetricSum (ρ t) order (K t).operator (fun i j => value period (e i j t)) -
      weightedMetricSum (ρ s) order (K s).operator (fun i j => value period (e i j s)) ≤
      ∫ u in s..t,
        viscousGrowthCoefficient period (K u) (K' u) κ m c ν (B u) *
          weightedMetricSum (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
        (ρ' u / ρ u) * weightedMetricLoss (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
        (((K u).bound : ℝ) / c) * weightedForcingSum (ρ u) order (fun i j => forcing i j u) := by
  let Q := fun i u => familyEnergy (K u).operator (fun j => value period (e i j u))
  let a := fun u => viscousGrowthCoefficient period (K u) (K' u) κ m c ν (B u)
  let F := fun i u => (((K u).bound : ℝ) / c) * familyNorm (fun j => forcing i j u)
  let w := fun i u => weight (ρ u) (order i)
  let w' := fun i u => (ρ' u / ρ u) * (order i : ℝ) * weight (ρ u) (order i)
  let A := fun i u => w i u * a u + w' i u
  let Ψ := fun i u => A i u * √(Q i u) + w i u * F i u
  have hQ (i : α) : ContinuousOn (Q i) (Icc s t) :=
    continuousOn_finsetSum Finset.univ (fun j _ => (hKc.clm_apply (hec i j)).inner (hec i j))
  have hQ0 (i : α) (u : ℝ) (hu : u ∈ Icc s t) : 0 ≤ Q i u := by
    have hcoer : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K u).operator v, v⟫_ℝ :=
      coefficientOperator_coercive (K u).coefficient (K u).measurable (K u).bound
        (K u).norm_bound (c ^ 2) (hpos u hu)
    exact (mul_nonneg (sq_nonneg c) (familySquaredNorm_nonneg _)).trans
      (familyEnergy_coercive (K u).operator (fun j => value period (e i j u)) c hcoer)
  have hregd (i : α) (δ : ℝ) (hδ : 0 < δ) (u : ℝ) (hu : u ∈ Ioo s t) :
      DifferentiableAt ℝ (fun v => √(Q i v + δ ^ 2)) u := by
    have hsymL : ∀ v w, ⟪(K u).operator v, w⟫_ℝ = ⟪v, (K u).operator w⟫_ℝ :=
      coefficientOperator_inner_swap (K u).coefficient (K u).measurable
        (K u).bound (K u).norm_bound (hsym u hu)
    have hd : HasDerivAt (Q i) (∑ j, (⟪K' u (value period (e i j u)), value period (e i j u)⟫_ℝ +
        2 * ⟪(K u).operator (value period (e i j u)), e' i j u⟫_ℝ)) u :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        metric_energy_hasDerivAt (fun v => (K v).operator) (fun v => value period (e i j v)) u (K' u) (e' i j u)
          (hKt u hu) (het i j u hu) hsymL)
    have hq := hQ0 i u ⟨hu.1.le, hu.2.le⟩
    exact (HasDerivAt.sqrt (hd.add_const (δ ^ 2)) (by nlinarith : Q i u + δ ^ 2 ≠ 0)).differentiableAt
  have hreg (i : α) (δ : ℝ) (hδ : 0 < δ) (u : ℝ) (hu : u ∈ Ioo s t) :
      deriv (fun v => √(Q i v + δ ^ 2)) u ≤ a u * √(Q i u + δ ^ 2) + F i u := by
    exact finite_sobolev_viscous_energy period hq κ m K (G u) (e i) u δ c ν (K' u)
      (fun j => e' i j u) (fun j => p i j u) (fun j => forcing i j u) (z u)
      hδ hc hν (hKt u hu) (fun j => het i j u hu)
      (hsym u hu) (hpos u ⟨hu.1.le, hu.2.le⟩) (hKG u hu) (fun j => hediv i j u hu)
      (fun j => hp i j u hu) (hz u hu) (B u) (hzB u hu) (fun j => heq i j u hu)

  have hi (i : α) : w i t * √(Q i t) - w i s * √(Q i s) ≤ ∫ u in s..t, Ψ i u := by
    apply weighted_root_integral_of_deriv_bound (Q i) a (F i) (w i) (w' i) s t
      hst (hQ i) (hQ0 i) ?_ ?_ ?_ (hregd i) (hreg i) (hAint i) (hFint i)
    · exact (hρc.pow (order i)).div_const (((order i).factorial : ℝ) ^ 2)
    · intro u hu
      exact (weight_pos (hρpos u ⟨hu.1.le, hu.2.le⟩) (order i)).le
    · intro u hu
      exact weight_hasDerivAt ρ (ρ' u) u (hρd u hu) (hρpos u ⟨hu.1.le, hu.2.le⟩) (order i)
  have hΨ (i : α) : IntervalIntegrable (Ψ i) volume s t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    exact ((hAint i).mul_continuousOn (hQ i).sqrt isCompact_Icc).add (hFint i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => hi i)
  rw [Finset.sum_sub_distrib] at hsum
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hΨ i)] at hsum
  have halg (u : ℝ) : (∑ i, Ψ i u) =
      a u * weightedMetricSum (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
      (ρ' u / ρ u) * weightedMetricLoss (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
      (((K u).bound : ℝ) / c) * weightedForcingSum (ρ u) order (fun i j => forcing i j u) := by
    simp only [Ψ, A, w, w', F, Q, weightedMetricSum, weightedMetricLoss, weightedForcingSum,
      familyMetricNorm, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  simpa only [halg, w, Q, a, weightedMetricSum, familyMetricNorm] using hsum

end EulerWeightedSobolevEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual finite-Sobolev viscous PDE energy estimate passes to strong limits without a time derivative of a zero norm. -/

noncomputable section

namespace EulerPDEEnergyLimit

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerMetricHeatEnergy EulerFiniteMetricEnergy
  EulerWeightedSobolevEnergy EulerWeightedCylinderEnergy EulerSobolevMetricTransport
  EulerVolterraConvolution EulerTimeLp EulerTimeLpPairing EulerPacketWeights
open scoped Topology

/-- Equality of an actual scalar integrand with three continuous weighted paths identifies its interval integral. -/
theorem integral_eq_three_paths (T : ℝ) (hT : 0 ≤ T)
    (a b c X Y Z : C(Icc (0 : ℝ) T, ℝ)) (f : ℝ → ℝ)
    (hf : ∀ r ∈ Icc 0 T, f r = extendPath T hT a r * extendPath T hT X r +
      extendPath T hT b r * extendPath T hT Y r + extendPath T hT c r * extendPath T hT Z r) :
    (∫ r in (0 : ℝ)..T, f r) =
      (∫ r in (0 : ℝ)..T, extendPath T hT a r * extendPath T hT X r) +
      (∫ r in (0 : ℝ)..T, extendPath T hT b r * extendPath T hT Y r) +
      ∫ r in (0 : ℝ)..T, extendPath T hT c r * extendPath T hT Z r := by
  rw [← integral_three_paths T hT a b c X Y Z]
  apply intervalIntegral.integral_congr
  intro r hr
  exact hf r (by simpa only [uIcc_of_le hT] using hr)

variable (period : ℝ) [Fact (0 < period)]

/-- Actual smooth-in-time finite-Sobolev PDE approximations imply the limiting signed integral energy bound.
The premises include their literal PDEs and strong convergence, never an assumed energy inequality. -/
theorem weighted_pde_energy_limit {α β : Type*} [Fintype α] [Fintype β] {q : ℕ} (hq : 3 ≤ q)
    (T : ℝ) (hT : 0 ≤ T) (order : α → ℕ) (ρ ρ' : ℝ → ℝ)
    (κ : ℝ) (m : Vector3) (K G : ℝ → SmoothCoefficient period)
    (e : ℕ → α → β → ℝ → SobolevSpace period 2)
    (e' p forcing : ℕ → α → β → ℝ → LiftL2 period) (z : ℝ → SobolevSpace period q)
    (c ν : ℝ) (K' : ℝ → LiftL2 period →L[ℝ] LiftL2 period) (B : ℝ → NNReal)
    (hc : 0 < c) (hν : 0 ≤ ν)
    (hρc : ContinuousOn ρ (Icc 0 T)) (hρpos : ∀ r ∈ Icc 0 T, 0 < ρ r)
    (hρd : ∀ r ∈ Ioo 0 T, HasDerivAt ρ (ρ' r) r)
    (hKc : ContinuousOn (fun r => (K r).operator) (Icc 0 T))
    (hec : ∀ n i j, ContinuousOn (fun r => value period (e n i j r)) (Icc 0 T))
    (hKt : ∀ r ∈ Ioo 0 T, HasDerivAt (fun v => (K v).operator) (K' r) r)
    (het : ∀ n i j r, r ∈ Ioo 0 T → HasDerivAt (fun v => value period (e n i j v)) (e' n i j r) r)
    (hsym : ∀ r ∈ Ioo 0 T, ∀ x v w, ⟪(K r).coefficient x v, w⟫_ℝ = ⟪v, (K r).coefficient x w⟫_ℝ)
    (hpos : ∀ r ∈ Icc 0 T, ∀ x v, c^2*‖v‖^2 ≤ ⟪(K r).coefficient x v, v⟫_ℝ)
    (hKG : ∀ r ∈ Ioo 0 T, ∀ x v, (K r).coefficient x ((G r).coefficient x v) = v)
    (hediv : ∀ n i j r, r ∈ Ioo 0 T → value period (e n i j r) ∈ divergenceFreeSpace period κ m)
    (hp : ∀ n i j r, r ∈ Ioo 0 T → p n i j r ∈ gradientSpace period κ m)
    (hz : ∀ r ∈ Ioo 0 T, value period (z r) ∈ divergenceFreeSpace period κ m)
    (hzB : ∀ r ∈ Ioo 0 T, ∀ᵐ x ∂liftMeasure period, ‖value period (z r) x‖ ≤ B r)
    (heq : ∀ n i j r, r ∈ Ioo 0 T → e' n i j r +
      transportOperator period hq κ m (z r) (restrictOperator period (by norm_num : 1 ≤ 2) (e n i j r)) +
        (G r).operator (p n i j r) = forcing n i j r + ν • jetLaplacian period (toJet period (e n i j r)))
    (hAint : ∀ i, IntegrableOn (fun r => weight (ρ r) (order i) *
      viscousGrowthCoefficient period (K r) (K' r) κ m c ν (B r) +
      (ρ' r / ρ r) * (order i : ℝ) * weight (ρ r) (order i)) (Icc 0 T))
    (hFint : ∀ n i, IntegrableOn (fun r => weight (ρ r) (order i) *
      ((((K r).bound : ℝ) / c) * familyNorm (fun j => forcing n i j r))) (Icc 0 T))
    (a b d : C(Icc (0 : ℝ) T, ℝ))
    (ha : ∀ r ∈ Icc 0 T, viscousGrowthCoefficient period (K r) (K' r) κ m c ν (B r) = extendPath T hT a r)
    (hb : ∀ r ∈ Icc 0 T, ρ' r / ρ r = extendPath T hT b r)
    (hd : ∀ r ∈ Icc 0 T, ((K r).bound : ℝ) / c = extendPath T hT d r)
    (X Y Z : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (hXdef : ∀ n r, r ∈ Icc 0 T → weightedMetricSum (ρ r) order (K r).operator
      (fun i j => value period (e n i j r)) = extendPath T hT (X n) r)
    (hYdef : ∀ n r, r ∈ Icc 0 T → weightedMetricLoss (ρ r) order (K r).operator
      (fun i j => value period (e n i j r)) = extendPath T hT (Y n) r)
    (hZdef : ∀ n r, r ∈ Icc 0 T → weightedForcingSum (ρ r) order
      (fun i j => forcing n i j r) = extendPath T hT (Z n) r)
    (x y : C(Icc (0 : ℝ) T, ℝ)) (f : TimeLp T ℝ)
    (hX : Filter.Tendsto X Filter.atTop (𝓝 x)) (hY : Filter.Tendsto Y Filter.atTop (𝓝 y))
    (hZ : Filter.Tendsto (fun n => pathLp T hT (Z n)) Filter.atTop (𝓝 f)) :
    x ⟨T, hT, le_rfl⟩ - x ⟨0, le_rfl, hT⟩ ≤
      (∫ r in (0 : ℝ)..T, extendPath T hT a r * extendPath T hT x r) +
      (∫ r in (0 : ℝ)..T, extendPath T hT b r * extendPath T hT y r) +
      ∫ r, pathLp T hT d r * f r ∂timeMeasure T := by
  apply integral_energy_limit T hT a b (pathLp T hT d) X Y (fun n => pathLp T hT (Z n)) x y f hX hY hZ
  intro n
  have h := weighted_sobolev_energy_integral period hq order ρ ρ' κ m K G
    (e n) (e' n) (p n) (forcing n) z 0 T c ν K' B hT hc hν hρc hρpos hρd hKc (hec n) hKt (het n)
    hsym hpos hKG (hediv n) (hp n) hz hzB (heq n) hAint (hFint n)
  rw [hXdef n T ⟨hT, le_rfl⟩, hXdef n 0 ⟨le_rfl, hT⟩] at h
  have hevalT : extendPath T hT (X n) T = X n ⟨T, hT, le_rfl⟩ := congrArg (X n) (projIcc_of_mem hT ⟨hT, le_rfl⟩)
  have heval0 : extendPath T hT (X n) 0 = X n ⟨0, le_rfl, hT⟩ := congrArg (X n) (projIcc_of_mem hT ⟨le_rfl, hT⟩)
  rw [hevalT, heval0] at h
  have hi := integral_eq_three_paths T hT a b d (X n) (Y n) (Z n)
    (fun r => viscousGrowthCoefficient period (K r) (K' r) κ m c ν (B r) *
      weightedMetricSum (ρ r) order (K r).operator (fun i j => value period (e n i j r)) +
      (ρ' r / ρ r) * weightedMetricLoss (ρ r) order (K r).operator (fun i j => value period (e n i j r)) +
      (((K r).bound : ℝ) / c) * weightedForcingSum (ρ r) order (fun i j => forcing n i j r))
    (fun r hr => by rw [ha r hr, hb r hr, hd r hr, hXdef n r hr, hYdef n r hr, hZdef n r hr])
  rw [hi] at h
  rw [← inner_eq_integral, path_inner_eq_integral]
  exact h

end EulerPDEEnergyLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine finite-Sobolev PDE energy passage on every time subinterval. -/

noncomputable section

namespace EulerPDESubintervalEnergyLimit

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerMetricHeatEnergy EulerFiniteMetricEnergy
  EulerWeightedSobolevEnergy EulerWeightedCylinderEnergy EulerSobolevMetricTransport
  EulerVolterraConvolution EulerTimeLp EulerTimeLpPairing EulerPacketWeights EulerTimeLpSubinterval
open scoped Topology

/-- Three continuous weighted paths identify the actual scalar integral on an arbitrary time subinterval. -/
theorem integral_eq_three_subinterval_paths (T : ℝ) (hT : 0 ≤ T) (s t : ℝ) (hst : s ≤ t)
    (a b c X Y Z : C(Icc (0 : ℝ) T, ℝ)) (f : ℝ → ℝ)
    (hf : ∀ r ∈ Icc s t, f r = extendPath T hT a r * extendPath T hT X r +
      extendPath T hT b r * extendPath T hT Y r + extendPath T hT c r * extendPath T hT Z r) :
    (∫ r in s..t, f r) =
      (∫ r in s..t, extendPath T hT a r * extendPath T hT X r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT Y r) +
      ∫ r in s..t, extendPath T hT c r * extendPath T hT Z r := by
  have ha := ((extendPath_continuous T hT a).mul (extendPath_continuous T hT X)).intervalIntegrable (μ := volume) s t
  have hb := ((extendPath_continuous T hT b).mul (extendPath_continuous T hT Y)).intervalIntegrable (μ := volume) s t
  have hc := ((extendPath_continuous T hT c).mul (extendPath_continuous T hT Z)).intervalIntegrable (μ := volume) s t
  change IntervalIntegrable (fun r => extendPath T hT a r * extendPath T hT X r) volume s t at ha
  change IntervalIntegrable (fun r => extendPath T hT b r * extendPath T hT Y r) volume s t at hb
  change IntervalIntegrable (fun r => extendPath T hT c r * extendPath T hT Z r) volume s t at hc
  rw [← intervalIntegral.integral_add ha hb, ← intervalIntegral.integral_add (ha.add hb) hc]
  apply intervalIntegral.integral_congr
  intro r hr
  exact hf r (by simpa only [uIcc_of_le hst] using hr)

variable (period : ℝ) [Fact (0 < period)]

/-- Actual smooth-in-time finite-Sobolev PDE approximations imply the limiting signed integral energy bound.
The premises include their literal PDEs and strong convergence, never an assumed energy inequality. -/
theorem weighted_pde_energy_subinterval_limit {α β : Type*} [Fintype α] [Fintype β] {q : ℕ} (hq : 3 ≤ q)
    (T : ℝ) (hT : 0 ≤ T) (s t : ℝ) (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (order : α → ℕ) (ρ ρ' : ℝ → ℝ)
    (κ : ℝ) (m : Vector3) (K G : ℝ → SmoothCoefficient period)
    (e : ℕ → α → β → ℝ → SobolevSpace period 2)
    (e' p forcing : ℕ → α → β → ℝ → LiftL2 period) (z : ℝ → SobolevSpace period q)
    (c ν : ℝ) (K' : ℝ → LiftL2 period →L[ℝ] LiftL2 period) (B : ℝ → NNReal)
    (hc : 0 < c) (hν : 0 ≤ ν)
    (hρc : ContinuousOn ρ (Icc 0 T)) (hρpos : ∀ r ∈ Icc 0 T, 0 < ρ r)
    (hρd : ∀ r ∈ Ioo 0 T, HasDerivAt ρ (ρ' r) r)
    (hKc : ContinuousOn (fun r => (K r).operator) (Icc 0 T))
    (hec : ∀ n i j, ContinuousOn (fun r => value period (e n i j r)) (Icc 0 T))
    (hKt : ∀ r ∈ Ioo 0 T, HasDerivAt (fun v => (K v).operator) (K' r) r)
    (het : ∀ n i j r, r ∈ Ioo 0 T → HasDerivAt (fun v => value period (e n i j v)) (e' n i j r) r)
    (hsym : ∀ r ∈ Ioo 0 T, ∀ x v w, ⟪(K r).coefficient x v, w⟫_ℝ = ⟪v, (K r).coefficient x w⟫_ℝ)
    (hpos : ∀ r ∈ Icc 0 T, ∀ x v, c^2*‖v‖^2 ≤ ⟪(K r).coefficient x v, v⟫_ℝ)
    (hKG : ∀ r ∈ Ioo 0 T, ∀ x v, (K r).coefficient x ((G r).coefficient x v) = v)
    (hediv : ∀ n i j r, r ∈ Ioo 0 T → value period (e n i j r) ∈ divergenceFreeSpace period κ m)
    (hp : ∀ n i j r, r ∈ Ioo 0 T → p n i j r ∈ gradientSpace period κ m)
    (hz : ∀ r ∈ Ioo 0 T, value period (z r) ∈ divergenceFreeSpace period κ m)
    (hzB : ∀ r ∈ Ioo 0 T, ∀ᵐ x ∂liftMeasure period, ‖value period (z r) x‖ ≤ B r)
    (heq : ∀ n i j r, r ∈ Ioo 0 T → e' n i j r +
      transportOperator period hq κ m (z r) (restrictOperator period (by norm_num : 1 ≤ 2) (e n i j r)) +
        (G r).operator (p n i j r) = forcing n i j r + ν • jetLaplacian period (toJet period (e n i j r)))
    (hAint : ∀ i, IntegrableOn (fun r => weight (ρ r) (order i) *
      viscousGrowthCoefficient period (K r) (K' r) κ m c ν (B r) +
      (ρ' r / ρ r) * (order i : ℝ) * weight (ρ r) (order i)) (Icc 0 T))
    (hFint : ∀ n i, IntegrableOn (fun r => weight (ρ r) (order i) *
      ((((K r).bound : ℝ) / c) * familyNorm (fun j => forcing n i j r))) (Icc 0 T))
    (a b d : C(Icc (0 : ℝ) T, ℝ))
    (ha : ∀ r ∈ Icc 0 T, viscousGrowthCoefficient period (K r) (K' r) κ m c ν (B r) = extendPath T hT a r)
    (hb : ∀ r ∈ Icc 0 T, ρ' r / ρ r = extendPath T hT b r)
    (hd : ∀ r ∈ Icc 0 T, ((K r).bound : ℝ) / c = extendPath T hT d r)
    (X Y Z : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (hXdef : ∀ n r, r ∈ Icc 0 T → weightedMetricSum (ρ r) order (K r).operator
      (fun i j => value period (e n i j r)) = extendPath T hT (X n) r)
    (hYdef : ∀ n r, r ∈ Icc 0 T → weightedMetricLoss (ρ r) order (K r).operator
      (fun i j => value period (e n i j r)) = extendPath T hT (Y n) r)
    (hZdef : ∀ n r, r ∈ Icc 0 T → weightedForcingSum (ρ r) order
      (fun i j => forcing n i j r) = extendPath T hT (Z n) r)
    (x y : C(Icc (0 : ℝ) T, ℝ)) (f : TimeLp T ℝ)
    (hX : Filter.Tendsto X Filter.atTop (𝓝 x)) (hY : Filter.Tendsto Y Filter.atTop (𝓝 y))
    (hZ : Filter.Tendsto (fun n => pathLp T hT (Z n)) Filter.atTop (𝓝 f)) :
    x ⟨t, h0s.trans hst, htT⟩ - x ⟨s, h0s, hst.trans htT⟩ ≤
      (∫ r in s..t, extendPath T hT a r * extendPath T hT x r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT y r) +
      ∫ r in Icc s t, pathLp T hT d r * f r ∂timeMeasure T := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) T := fun _ hr => ⟨h0s.trans hr.1, hr.2.trans htT⟩
  have hsubo : Ioo s t ⊆ Ioo (0 : ℝ) T := fun _ hr => ⟨lt_of_le_of_lt h0s hr.1, lt_of_lt_of_le hr.2 htT⟩
  apply integral_energy_subinterval_limit T hT s t h0s hst htT a b (pathLp T hT d)
    X Y (fun n => pathLp T hT (Z n)) x y f hX hY hZ
  intro n
  have h := weighted_sobolev_energy_integral period hq order ρ ρ' κ m K G
    (e n) (e' n) (p n) (forcing n) z s t c ν K' B hst hc hν
    (hρc.mono hsub) (fun r hr => hρpos r (hsub hr)) (fun r hr => hρd r (hsubo hr))
    (hKc.mono hsub) (fun i j => (hec n i j).mono hsub) (fun r hr => hKt r (hsubo hr))
    (fun i j r hr => het n i j r (hsubo hr)) (fun r hr => hsym r (hsubo hr))
    (fun r hr => hpos r (hsub hr)) (fun r hr => hKG r (hsubo hr))
    (fun i j r hr => hediv n i j r (hsubo hr)) (fun i j r hr => hp n i j r (hsubo hr))
    (fun r hr => hz r (hsubo hr)) (fun r hr => hzB r (hsubo hr))
    (fun i j r hr => heq n i j r (hsubo hr))
    (fun i => (hAint i).mono_set hsub) (fun i => (hFint n i).mono_set hsub)
  rw [hXdef n t ⟨h0s.trans hst, htT⟩, hXdef n s ⟨h0s, hst.trans htT⟩] at h
  have hevalt : extendPath T hT (X n) t = X n ⟨t, h0s.trans hst, htT⟩ :=
    congrArg (X n) (projIcc_of_mem hT ⟨h0s.trans hst, htT⟩)
  have hevals : extendPath T hT (X n) s = X n ⟨s, h0s, hst.trans htT⟩ :=
    congrArg (X n) (projIcc_of_mem hT ⟨h0s, hst.trans htT⟩)
  rw [hevalt, hevals] at h
  have hi := integral_eq_three_subinterval_paths T hT s t hst a b d (X n) (Y n) (Z n)
    (fun r => viscousGrowthCoefficient period (K r) (K' r) κ m c ν (B r) *
      weightedMetricSum (ρ r) order (K r).operator (fun i j => value period (e n i j r)) +
      (ρ' r / ρ r) * weightedMetricLoss (ρ r) order (K r).operator (fun i j => value period (e n i j r)) +
      (((K r).bound : ℝ) / c) * weightedForcingSum (ρ r) order (fun i j => forcing n i j r))
    (fun r hr => by rw [ha r (hsub hr), hb r (hsub hr), hd r (hsub hr),
      hXdef n r (hsub hr), hYdef n r (hsub hr), hZdef n r (hsub hr)])
  rw [hi] at h
  rw [← subinterval_inner_eq, subinterval_path_inner T hT s t h0s hst htT]
  exact h

end EulerPDESubintervalEnergyLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual L² forcing bounds imply continuous scalar integral majorants on every time subinterval. -/

noncomputable section

namespace EulerTimeLpSubintervalBound

open MeasureTheory Set InnerProductSpace EulerTimeLp EulerVolterraConvolution EulerTimeLpSubinterval
  EulerPDESubintervalEnergyLimit

/-- Two genuine real L² time fields have an integrable product. -/
theorem integrable_time_product (T : ℝ) (u v : TimeLp T ℝ) :
    Integrable (fun t => u t*v t) (timeMeasure T) := by
  have h := L2.integrable_inner (𝕜 := ℝ) u v
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- A genuine almost-everywhere forcing bound gives its signed coefficient comparison on every time subinterval. -/
theorem subinterval_forcing_bound (T : ℝ) (hT : 0 ≤ T) (s t : ℝ)
    (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (k g : C(Icc (0 : ℝ) T, ℝ)) (hk : ∀ r, 0 ≤ k r) (F : TimeLp T ℝ)
    (hF : (F : ℝ → ℝ) ≤ᵐ[timeMeasure T] extendPath T hT g) :
    (∫ r in Icc s t, pathLp T hT k r*F r ∂timeMeasure T) ≤
      ∫ r in s..t, extendPath T hT k r*extendPath T hT g r := by
  have hi := (integrable_time_product T (pathLp T hT k) F).restrict (s := Icc s t)
  have hj := (integrable_time_product T (pathLp T hT k) (pathLp T hT g)).restrict (s := Icc s t)
  have h := integral_mono_ae hi hj (show
      (fun r => pathLp T hT k r*F r) ≤ᵐ[(timeMeasure T).restrict (Icc s t)]
        (fun r => pathLp T hT k r*pathLp T hT g r) from by
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_of_ae (pathLp_ae T hT k),
      ae_restrict_of_ae (pathLp_ae T hT g)] with r hr hkr hgr
    rw [hkr,hgr]
    exact mul_le_mul_of_nonneg_left hr (hk (projIcc 0 T hT r)))
  have he := (subinterval_inner_eq T s t (pathLp T hT k) (pathLp T hT g)).symm.trans
    (subinterval_path_inner T hT s t h0s hst htT k g)
  exact h.trans_eq he

/-- The actual continuous scalar right-hand side after an almost-everywhere forcing estimate. -/
def scalarEnergyRhs (T : ℝ) (a b k X Y F : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  a*X+b*Y+k*F

/-- Passing the actual forcing estimate through the integral yields a continuous scalar energy majorant. -/
theorem scalar_rhs_subinterval (T : ℝ) (hT : 0 ≤ T) (s t : ℝ)
    (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (a b k X Y g : C(Icc (0 : ℝ) T, ℝ)) (hk : ∀ r, 0 ≤ k r) (F : TimeLp T ℝ)
    (hF : (F : ℝ → ℝ) ≤ᵐ[timeMeasure T] extendPath T hT g)
    (he : X ⟨t,h0s.trans hst,htT⟩-X ⟨s,h0s,hst.trans htT⟩ ≤
      (∫ r in s..t, extendPath T hT a r*extendPath T hT X r)+
      (∫ r in s..t, extendPath T hT b r*extendPath T hT Y r)+
      ∫ r in Icc s t, pathLp T hT k r*F r ∂timeMeasure T) :
    X ⟨t,h0s.trans hst,htT⟩-X ⟨s,h0s,hst.trans htT⟩ ≤
      ∫ r in s..t, extendPath T hT (scalarEnergyRhs T a b k X Y g) r := by
  have h := he.trans (add_le_add (le_refl _) (subinterval_forcing_bound T hT s t h0s hst htT k g hk F hF))
  have hi := integral_eq_three_subinterval_paths T hT s t hst a b k X Y g
    (extendPath T hT (scalarEnergyRhs T a b k X Y g)) (fun _ _ => rfl)
  exact h.trans_eq hi.symm

end EulerTimeLpSubintervalBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous scalar majorants derived from actual coefficient budgets and actual nonlinear time fields. -/

noncomputable section

namespace EulerCorrectionEnergyMajorants

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerCorrectionEnergyTime EulerCorrectionEnergyBound
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerGevreyGrowthCoefficient EulerGevreyRestriction
  EulerNonlinearEnergyConstants EulerTimeLpSubintervalBound EulerTimeLp EulerVolterraConvolution
  EulerRegularizedTopBlocks EulerWeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual metric energy is nonnegative along every positive-radius solution path. -/
theorem energy_nonneg {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    0 ≤ energyPath period N hN T R (K.operatorPath period) e t := by
  rw [energyPath_apply]
  exact energyNorm_nonneg period N hN (R t) (S.radius_pos t) _ _

/-- Actual metric radius loss is nonnegative along the same solution path. -/
theorem loss_nonneg {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    0 ≤ lossPath period N hN T R (K.operatorPath period) e t := by
  rw [lossPath_apply]
  exact energyLoss_nonneg period N hN (R t) (S.radius_pos t) _ _

/-- The actual total velocity has the genuine metric-energy pointwise bound. -/
theorem velocity_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure period, ‖value period (velocityPath period D e t) x‖ ≤
      metricVelocityBound period K.c S.B0 (energyPath period N hN T R (K.operatorPath period) e t) := by
  have hz : EulerSobolevGevreyOperators.weightedNorm period 6 N (R t)
      (truncateOperator period (q+1) (D.approximation t)) ≤ S.B0 := by
    rw [weightedNorm_truncate period 6 N hN]
    exact S.background t
  rw [energyPath_apply]
  exact velocity_ae_metric period N hN (R t) (S.radius_pos t) (K.operatorPath period t)
    (truncateOperator period (q+1) (D.approximation t)) (e t) K.c S.B0 K.c_pos (K.operator_coercive period t) hz

/-- Adding the actual divergence-free approximation and error preserves the lifted constraint. -/
theorem velocity_divergenceFree {q : ℕ} {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) (t : Icc (0 : ℝ) T) :
    value period (velocityPath period D e t) ∈ divergenceFreeSpace period D.κ D.direction :=
  (divergenceFreeSpace period D.κ D.direction).add_mem (hz t) (he t)

/-- The fixed affine continuous majorant of actual metric growth. -/
def growthPath {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => K.growth0 period S.B0 + K.growth1 period * energyPath period N hN T R (K.operatorPath period) e t,
    continuous_const.add (continuous_const.mul (energyPath period N hN T R (K.operatorPath period) e).continuous)⟩

/-- The signed radius derivative divided by the actual positive radius. -/
def radiusLossPath {T : ℝ} (R Rdot : C(Icc (0 : ℝ) T, ℝ)) (hR : ∀ t, 0 < R t) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => Rdot t/R t, Rdot.continuous.div R.continuous (fun t => (hR t).ne')⟩

/-- The literal continuous nonlinear forcing majorant. -/
def forcingMajorant {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, ℝ) :=
  forcingBoundPath period N hN T R S.radius_pos (K.operatorPath period) e
    S.B S.M S.B0 S.B1 S.A0 S.A2 S.residual K.c S.Rc

/-- The actual metric-growth coefficient is bounded by the continuous affine majorant. -/
theorem growthPath_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (ν : ℝ) (hν : ν ≤ 1) (t : Icc (0 : ℝ) T) :
    viscousGrowthCoefficient period (K.metric t) (K.derivative t) D.κ D.direction K.c ν
      (metricVelocityBound period K.c S.B0 (energyPath period N hN T R (K.operatorPath period) e t)) ≤
      growthPath period S hN K e t :=
  viscousGrowth_fixed_metric period (K.metric t) (K.derivative t) D.κ D.direction K.c ν K.time K.first S.B0
    (energyPath period N hN T R (K.operatorPath period) e t) K.c_pos hν D.scale_bound D.direction_bound
    (K.time_le t) (K.first_le t) S.B0_nonneg (energy_nonneg period S hN K e t)

/-- The actual full-order nonlinear forcing has the continuous majorant derived from its genuine coefficient budgets. -/
theorem forcingMajorant_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e)) Filter.atTop (𝓝 U)) :
    (weightedCorrectionForcing period hq T hT D hG N hN R e U : ℝ → ℝ) ≤ᵐ[timeMeasure T]
      extendPath T hT (forcingMajorant period S hN K e) :=
  weightedCorrectionForcing_bound period hq T hT D hG (baseMetricJet period hq D) N hN R S.radius_pos
    S.Rc S.M S.B S.Rc_nonneg S.M_one_le S.B_nonneg S.inverse_five S.inverse_six S.radius_small
    S.metric_derivatives S.metric_base (S.base_bound period) e U hU S.B0 S.B1 S.A0 S.A2 S.residual S.A2_nonneg
    S.background S.background_derivative S.linear S.quadratic S.residual_bound (K.operatorPath period) K.c K.c_pos
    (K.operator_coercive period)

/-- The explicit cutoff-independent constant in the scalar shrinking-radius estimate. -/
def combinedConstant {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) {hT : 0 ≤ T} (K : MetricBudget period T hT D) : ℝ :=
  energyConstant period (K.growth0 period S.B0) (K.growth1 period) (K.multiplier period)
    S.B S.M S.B0 S.B1 S.A0 S.A2 K.c

/-- The actual combined constant is strictly positive. -/
theorem combinedConstant_pos {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) {hT : 0 ≤ T} (K : MetricBudget period T hT D) :
    0 < combinedConstant period S K := by
  obtain ⟨hg0,hg1,hk⟩ := K.constants_nonneg period S.B0 S.B0_nonneg
  exact energyConstant_pos period _ _ _ _ _ _ _ _ _ _ hg0 hg1 hk S.B_nonneg
    (zero_le_one.trans S.M_one_le) S.B0_nonneg S.B1_nonneg S.A0_nonneg S.A2_nonneg K.c_pos

end EulerCorrectionEnergyMajorants
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual lower Sobolev equation and its continuous source and pressure paths. -/

noncomputable section

namespace EulerCorrectionLowerData

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerCorrectionOperators EulerQuadraticSource
  EulerTimeCorrectionSource EulerGevreyOrderZero EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A local normed-group instance for the concrete lower Sobolev scale. -/
local instance lowerDataGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- A local real normed-space instance for the concrete lower Sobolev scale. -/
local instance lowerDataSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The same genuine correction coefficients and background restricted by one Sobolev order. -/
def lowerData {q : ℕ} {T : ℝ} (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t))) :
    CorrectionData period q (Icc (0 : ℝ) T) where
  κ := D.κ
  direction := D.direction
  scale_bound := D.scale_bound
  direction_bound := D.direction_bound
  metric := ⟨D.metric.coefficient, KG, hG⟩
  coercivity := D.coercivity
  coercivity_pos := D.coercivity_pos
  metric_pos := D.metric_pos
  linear := ⟨D.linear.coefficient, KL, hL⟩
  quadratic i := ⟨(D.quadratic i).coefficient, KQ i, hQ i⟩
  approximation := (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) D.approximation
  residual := (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) D.residual

/-- The actual nonlinear raw source along a continuous Sobolev path is continuous. -/
def rawPath {q : ℕ} (hq : 6 ≤ q) {T : ℝ} (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  ⟨fun t => D.rawSource period hq t (e t),
    (((D.coefficients period hq).forcing.continuous.add
      ((D.coefficients period hq).linear.continuous.clm_apply e.continuous)).add
      (((D.coefficients period hq).quadratic.continuous.clm_apply e.continuous).clm_apply e.continuous))⟩

/-- The actual projected nonlinear mild forcing along the continuous solution. -/
def forcingPath {q : ℕ} (hq : 6 ≤ q) {T : ℝ} (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  ⟨fun t => (D.coefficients period hq).apply t (e t),
    ((D.coefficients period hq).projection.continuous.clm_apply (rawPath period hq D e).continuous).neg⟩

/-- The actual signed coercive pressure along the continuous solution is continuous. -/
def pressurePath {q : ℕ} (hq : 6 ≤ q) {T : ℝ} (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  ⟨fun t => D.pressure period hq t (e t),
    ((positivePressurePath period T D.metric D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos).continuous.clm_apply
      (rawPath period hq D e).continuous).neg⟩

/-- The actual lower raw source is exactly the lower restriction used by the constructed Bochner source. -/
theorem rawPath_lower {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e t =
      lowerRawValue period hq T (EulerSobolevTransport.velocityComponents D.κ D.direction)
        (EulerSobolevTransport.velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
        D.linear D.quadratic KL KQ D.approximation D.residual e t :=
  correctionData_rawSource_split period (lowerData period D KG KL KQ hG hL hQ) hq t (e t)

/-- The actual continuous pressure path lies in the genuine lifted gradient space at every time. -/
theorem pressurePath_gradient {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    value period (pressurePath period hq D e t) ∈ gradientSpace period D.κ D.direction :=
  D.pressure_mem_gradient period hq t (e t)

end EulerCorrectionLowerData
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed higher nonlinear source and pressure restrict exactly to the actual lower mild equation. -/

noncomputable section

namespace EulerCorrectionEnergyRestriction

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerCorrectionOperators EulerSobolevTransport
  EulerCorrectionEnergyTime EulerCorrectionLowerData EulerTimeCorrectionSource EulerSobolevWordValueIdentity
  EulerTimeLp EulerVolterraConvolution EulerRegularizedTopBlocks
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual higher raw nonlinear time field restricts to the actual continuous source of the lower equation. -/
theorem rawTime_restriction {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e)) Filter.atTop (𝓝 U)) :
    (fun t => truncateOperator period q (rawTime period (by omega : 6 ≤ q+1) T hT D e U t)) =ᵐ[timeMeasure T]
      extendPath T hT (rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e) := by
  have h := rawSourceTime_restriction period hq T hT (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear D.quadratic KL KQ D.approximation D.residual e (reindexMaximalTime period q T U)
    (reindexMaximalTime_restriction period T hT e U hU)
  filter_upwards [h] with t ht
  exact ht.trans (rawPath_lower period hq D KG KL KQ hG hL hQ e (projIcc 0 T hT t)).symm

/-- The actual full-order projected time forcing restricts to the literal lower mild source without a source-regularity premise. -/
theorem sourceTime_restriction {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e)) Filter.atTop (𝓝 U)) :
    (fun t => truncateOperator period q (sourceTime period (by omega : 6 ≤ q+1) T hT D e U t)) =ᵐ[timeMeasure T]
      extendPath T hT (forcingPath period hq (lowerData period D KG KL KQ hG hL hQ) e) :=
  projectedTime_restriction period T hT D.metric KG D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos
    (rawTime period (by omega : 6 ≤ q+1) T hT D e U)
    (extendPath T hT (rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e))
    (rawTime_restriction period hq T hT D KG KL KQ hG hL hQ e U hU)

/-- The actual full-order signed pressure restricts exactly to the continuous pressure in the lower correction equation. -/
theorem signedPressureTime_restriction {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n e)) Filter.atTop (𝓝 U)) :
    (fun t => truncateOperator period q (signedPressureTime period (by omega : 6 ≤ q+1) T hT D e U t)) =ᵐ[timeMeasure T]
      extendPath T hT (pressurePath period hq (lowerData period D KG KL KQ hG hL hQ) e) :=
  pressureTime_restriction period T hT D.metric KG D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos
    (rawTime period (by omega : 6 ≤ q+1) T hT D e U)
    (extendPath T hT (rawPath period hq (lowerData period D KG KL KQ hG hL hQ) e))
    (rawTime_restriction period hq T hT D KG KL KQ hG hL hQ e U hU)

end EulerCorrectionEnergyRestriction
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite-Sobolev viscous PDE energy with continuous scalar majorants, requiring no measurability of coefficient-bound witnesses. -/

noncomputable section

namespace EulerWeightedSobolevMajorant

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace EulerMetricEnergyEvolution
  EulerMetricHeatEnergy EulerFiniteMetricEnergy EulerCylinderViscousEnergy EulerWeightedRootLimit
  EulerPacketWeights EulerWeightedEnergy EulerWeightedCylinderEnergy EulerSobolevMetricTransport
  EulerSobolevViscousEnergy
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Continuous scalar majorants give the finite Gevrey integral inequality directly from the actual viscous PDE.
The signed radius term is retained exactly, and no differentiability of the unregularized norm is assumed. -/
theorem weighted_sobolev_energy_majorized {α β : Type*} [Fintype α] [Fintype β] {q : ℕ} (hq : 3 ≤ q)
    (order : α → ℕ) (ρ ρ' : ℝ → ℝ)
    (κ : ℝ) (m : Vector3) (K G : ℝ → SmoothCoefficient period)
    (e : α → β → ℝ → SobolevSpace period 2) (e' p forcing : α → β → ℝ → LiftL2 period)
    (z : ℝ → SobolevSpace period q)
    (s t c ν : ℝ) (K' : ℝ → LiftL2 period →L[ℝ] LiftL2 period) (B : ℝ → ℝ≥0) (growth multiplier : ℝ → ℝ)
    (hst : s ≤ t) (hc : 0 < c) (hν : 0 ≤ ν)
    (hgrowth : ∀ u ∈ Ioo s t, viscousGrowthCoefficient period (K u) (K' u) κ m c ν (B u) ≤ growth u)
    (hmultiplier : ∀ u ∈ Ioo s t, ((K u).bound : ℝ) / c ≤ multiplier u)
    (hρc : ContinuousOn ρ (Icc s t)) (hρpos : ∀ u ∈ Icc s t, 0 < ρ u)
    (hρd : ∀ u ∈ Ioo s t, HasDerivAt ρ (ρ' u) u)
    (hKc : ContinuousOn (fun u => (K u).operator) (Icc s t))
    (hec : ∀ i j, ContinuousOn (fun u => value period (e i j u)) (Icc s t))
    (hKt : ∀ u ∈ Ioo s t, HasDerivAt (fun v => (K v).operator) (K' u) u)
    (het : ∀ i j u, u ∈ Ioo s t → HasDerivAt (fun v => value period (e i j v)) (e' i j u) u)
    (hsym : ∀ u ∈ Ioo s t, ∀ x v w,
      ⟪(K u).coefficient x v, w⟫_ℝ = ⟪v, (K u).coefficient x w⟫_ℝ)
    (hpos : ∀ u ∈ Icc s t, ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K u).coefficient x v, v⟫_ℝ)
    (hKG : ∀ u ∈ Ioo s t, ∀ x v, (K u).coefficient x ((G u).coefficient x v) = v)
    (hediv : ∀ i j u, u ∈ Ioo s t → value period (e i j u) ∈ divergenceFreeSpace period κ m)
    (hp : ∀ i j u, u ∈ Ioo s t → p i j u ∈ gradientSpace period κ m)
    (hz : ∀ u ∈ Ioo s t, value period (z u) ∈ divergenceFreeSpace period κ m)
    (hzB : ∀ u ∈ Ioo s t, ∀ᵐ x ∂liftMeasure period, ‖value period (z u) x‖ ≤ B u)
    (heq : ∀ i j u, u ∈ Ioo s t → e' i j u +
      transportOperator period hq κ m (z u) (restrictOperator period (by norm_num : 1 ≤ 2) (e i j u)) +
        (G u).operator (p i j u) = forcing i j u + ν • jetLaplacian period (toJet period (e i j u)))
    (hAint : ∀ i, IntegrableOn (fun u => weight (ρ u) (order i) *
        growth u +
      (ρ' u / ρ u) * (order i : ℝ) * weight (ρ u) (order i)) (Icc s t))
    (hFint : ∀ i, IntegrableOn (fun u => weight (ρ u) (order i) *
      (multiplier u * familyNorm (fun j => forcing i j u))) (Icc s t)) :
    weightedMetricSum (ρ t) order (K t).operator (fun i j => value period (e i j t)) -
      weightedMetricSum (ρ s) order (K s).operator (fun i j => value period (e i j s)) ≤
      ∫ u in s..t,
        growth u *
          weightedMetricSum (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
        (ρ' u / ρ u) * weightedMetricLoss (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
        multiplier u * weightedForcingSum (ρ u) order (fun i j => forcing i j u) := by
  let Q := fun i u => familyEnergy (K u).operator (fun j => value period (e i j u))
  let a := fun u => growth u
  let F := fun i u => multiplier u * familyNorm (fun j => forcing i j u)
  let w := fun i u => weight (ρ u) (order i)
  let w' := fun i u => (ρ' u / ρ u) * (order i : ℝ) * weight (ρ u) (order i)
  let A := fun i u => w i u * a u + w' i u
  let Ψ := fun i u => A i u * √(Q i u) + w i u * F i u
  have hQ (i : α) : ContinuousOn (Q i) (Icc s t) :=
    continuousOn_finsetSum Finset.univ (fun j _ => (hKc.clm_apply (hec i j)).inner (hec i j))
  have hQ0 (i : α) (u : ℝ) (hu : u ∈ Icc s t) : 0 ≤ Q i u := by
    have hcoer : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K u).operator v, v⟫_ℝ :=
      coefficientOperator_coercive (K u).coefficient (K u).measurable (K u).bound
        (K u).norm_bound (c ^ 2) (hpos u hu)
    exact (mul_nonneg (sq_nonneg c) (familySquaredNorm_nonneg _)).trans
      (familyEnergy_coercive (K u).operator (fun j => value period (e i j u)) c hcoer)
  have hregd (i : α) (δ : ℝ) (hδ : 0 < δ) (u : ℝ) (hu : u ∈ Ioo s t) :
      DifferentiableAt ℝ (fun v => √(Q i v + δ ^ 2)) u := by
    have hsymL : ∀ v w, ⟪(K u).operator v, w⟫_ℝ = ⟪v, (K u).operator w⟫_ℝ :=
      coefficientOperator_inner_swap (K u).coefficient (K u).measurable
        (K u).bound (K u).norm_bound (hsym u hu)
    have hd : HasDerivAt (Q i) (∑ j, (⟪K' u (value period (e i j u)), value period (e i j u)⟫_ℝ +
        2 * ⟪(K u).operator (value period (e i j u)), e' i j u⟫_ℝ)) u :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        metric_energy_hasDerivAt (fun v => (K v).operator) (fun v => value period (e i j v)) u (K' u) (e' i j u)
          (hKt u hu) (het i j u hu) hsymL)
    have hq := hQ0 i u ⟨hu.1.le, hu.2.le⟩
    exact (HasDerivAt.sqrt (hd.add_const (δ ^ 2)) (by nlinarith : Q i u + δ ^ 2 ≠ 0)).differentiableAt
  have hreg (i : α) (δ : ℝ) (hδ : 0 < δ) (u : ℝ) (hu : u ∈ Ioo s t) :
      deriv (fun v => √(Q i v + δ ^ 2)) u ≤ a u * √(Q i u + δ ^ 2) + F i u := by
    have h := finite_sobolev_viscous_energy period hq κ m K (G u) (e i) u δ c ν (K' u)
      (fun j => e' i j u) (fun j => p i j u) (fun j => forcing i j u) (z u)
      hδ hc hν (hKt u hu) (fun j => het i j u hu)
      (hsym u hu) (hpos u ⟨hu.1.le, hu.2.le⟩) (hKG u hu) (fun j => hediv i j u hu)
      (fun j => hp i j u hu) (hz u hu) (B u) (hzB u hu) (fun j => heq i j u hu)
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_right (hgrowth u hu) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (hmultiplier u hu) (familyNorm_nonneg _)))

  have hi (i : α) : w i t * √(Q i t) - w i s * √(Q i s) ≤ ∫ u in s..t, Ψ i u := by
    apply weighted_root_integral_of_deriv_bound (Q i) a (F i) (w i) (w' i) s t
      hst (hQ i) (hQ0 i) ?_ ?_ ?_ (hregd i) (hreg i) (hAint i) (hFint i)
    · exact (hρc.pow (order i)).div_const (((order i).factorial : ℝ) ^ 2)
    · intro u hu
      exact (weight_pos (hρpos u ⟨hu.1.le, hu.2.le⟩) (order i)).le
    · intro u hu
      exact weight_hasDerivAt ρ (ρ' u) u (hρd u hu) (hρpos u ⟨hu.1.le, hu.2.le⟩) (order i)
  have hΨ (i : α) : IntervalIntegrable (Ψ i) volume s t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    exact ((hAint i).mul_continuousOn (hQ i).sqrt isCompact_Icc).add (hFint i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => hi i)
  rw [Finset.sum_sub_distrib] at hsum
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hΨ i)] at hsum
  have halg (u : ℝ) : (∑ i, Ψ i u) =
      a u * weightedMetricSum (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
      (ρ' u / ρ u) * weightedMetricLoss (ρ u) order (K u).operator (fun i j => value period (e i j u)) +
      multiplier u * weightedForcingSum (ρ u) order (fun i j => forcing i j u) := by
    simp only [Ψ, A, w, w', F, Q, weightedMetricSum, weightedMetricLoss, weightedForcingSum,
      familyMetricNorm, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  simpa only [halg, w, Q, a, weightedMetricSum, familyMetricNorm] using hsum

end EulerWeightedSobolevMajorant
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual PDE energy passage with continuous scalar majorants on every time subinterval. -/

noncomputable section

namespace EulerPDEMajorantLimit

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerMetricHeatEnergy EulerFiniteMetricEnergy
  EulerWeightedSobolevMajorant EulerWeightedCylinderEnergy EulerSobolevMetricTransport
  EulerVolterraConvolution EulerTimeLp EulerTimeLpPairing EulerPacketWeights EulerTimeLpSubinterval
  EulerPDESubintervalEnergyLimit
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual smooth-in-time finite-Sobolev PDE approximations imply the limiting signed integral energy bound.
The premises include their literal PDEs and strong convergence, never an assumed energy inequality. -/
theorem weighted_pde_majorized_subinterval_limit {α β : Type*} [Fintype α] [Fintype β] {q : ℕ} (hq : 3 ≤ q)
    (T : ℝ) (hT : 0 ≤ T) (s t : ℝ) (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (order : α → ℕ) (a b d : C(Icc (0 : ℝ) T, ℝ)) (ρ ρ' : ℝ → ℝ)
    (κ : ℝ) (m : Vector3) (K G : ℝ → SmoothCoefficient period)
    (e : ℕ → α → β → ℝ → SobolevSpace period 2)
    (e' p forcing : ℕ → α → β → ℝ → LiftL2 period) (z : ℝ → SobolevSpace period q)
    (c ν : ℝ) (K' : ℝ → LiftL2 period →L[ℝ] LiftL2 period) (B : ℝ → NNReal)
    (hc : 0 < c) (hν : 0 ≤ ν)
    (hρc : ContinuousOn ρ (Icc 0 T)) (hρpos : ∀ r ∈ Icc 0 T, 0 < ρ r)
    (hρd : ∀ r ∈ Ioo 0 T, HasDerivAt ρ (ρ' r) r)
    (hKc : ContinuousOn (fun r => (K r).operator) (Icc 0 T))
    (hec : ∀ n i j, ContinuousOn (fun r => value period (e n i j r)) (Icc 0 T))
    (hKt : ∀ r ∈ Ioo 0 T, HasDerivAt (fun v => (K v).operator) (K' r) r)
    (het : ∀ n i j r, r ∈ Ioo 0 T → HasDerivAt (fun v => value period (e n i j v)) (e' n i j r) r)
    (hsym : ∀ r ∈ Ioo 0 T, ∀ x v w, ⟪(K r).coefficient x v, w⟫_ℝ = ⟪v, (K r).coefficient x w⟫_ℝ)
    (hpos : ∀ r ∈ Icc 0 T, ∀ x v, c^2*‖v‖^2 ≤ ⟪(K r).coefficient x v, v⟫_ℝ)
    (hKG : ∀ r ∈ Ioo 0 T, ∀ x v, (K r).coefficient x ((G r).coefficient x v) = v)
    (hediv : ∀ n i j r, r ∈ Ioo 0 T → value period (e n i j r) ∈ divergenceFreeSpace period κ m)
    (hp : ∀ n i j r, r ∈ Ioo 0 T → p n i j r ∈ gradientSpace period κ m)
    (hz : ∀ r ∈ Ioo 0 T, value period (z r) ∈ divergenceFreeSpace period κ m)
    (hzB : ∀ r ∈ Ioo 0 T, ∀ᵐ x ∂liftMeasure period, ‖value period (z r) x‖ ≤ B r)
    (heq : ∀ n i j r, r ∈ Ioo 0 T → e' n i j r +
      transportOperator period hq κ m (z r) (restrictOperator period (by norm_num : 1 ≤ 2) (e n i j r)) +
        (G r).operator (p n i j r) = forcing n i j r + ν • jetLaplacian period (toJet period (e n i j r)))
    (hAint : ∀ i, IntegrableOn (fun r => weight (ρ r) (order i) * extendPath T hT a r +
      (ρ' r / ρ r) * (order i : ℝ) * weight (ρ r) (order i)) (Icc 0 T))
    (hFint : ∀ n i, IntegrableOn (fun r => weight (ρ r) (order i) *
      (extendPath T hT d r * familyNorm (fun j => forcing n i j r))) (Icc 0 T))
    (ha : ∀ r ∈ Icc 0 T, viscousGrowthCoefficient period (K r) (K' r) κ m c ν (B r) ≤ extendPath T hT a r)
    (hb : ∀ r ∈ Icc 0 T, ρ' r / ρ r = extendPath T hT b r)
    (hd : ∀ r ∈ Icc 0 T, ((K r).bound : ℝ) / c ≤ extendPath T hT d r)
    (X Y Z : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (hXdef : ∀ n r, r ∈ Icc 0 T → weightedMetricSum (ρ r) order (K r).operator
      (fun i j => value period (e n i j r)) = extendPath T hT (X n) r)
    (hYdef : ∀ n r, r ∈ Icc 0 T → weightedMetricLoss (ρ r) order (K r).operator
      (fun i j => value period (e n i j r)) = extendPath T hT (Y n) r)
    (hZdef : ∀ n r, r ∈ Icc 0 T → weightedForcingSum (ρ r) order
      (fun i j => forcing n i j r) = extendPath T hT (Z n) r)
    (x y : C(Icc (0 : ℝ) T, ℝ)) (f : TimeLp T ℝ)
    (hX : Filter.Tendsto X Filter.atTop (𝓝 x)) (hY : Filter.Tendsto Y Filter.atTop (𝓝 y))
    (hZ : Filter.Tendsto (fun n => pathLp T hT (Z n)) Filter.atTop (𝓝 f)) :
    x ⟨t, h0s.trans hst, htT⟩ - x ⟨s, h0s, hst.trans htT⟩ ≤
      (∫ r in s..t, extendPath T hT a r * extendPath T hT x r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT y r) +
      ∫ r in Icc s t, pathLp T hT d r * f r ∂timeMeasure T := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) T := fun _ hr => ⟨h0s.trans hr.1, hr.2.trans htT⟩
  have hsubo : Ioo s t ⊆ Ioo (0 : ℝ) T := fun _ hr => ⟨lt_of_le_of_lt h0s hr.1, lt_of_lt_of_le hr.2 htT⟩
  apply integral_energy_subinterval_limit T hT s t h0s hst htT a b (pathLp T hT d)
    X Y (fun n => pathLp T hT (Z n)) x y f hX hY hZ
  intro n
  have h := weighted_sobolev_energy_majorized period hq order ρ ρ' κ m K G
    (e n) (e' n) (p n) (forcing n) z s t c ν K' B (extendPath T hT a) (extendPath T hT d) hst hc hν
    (fun r hr => ha r (hsub ⟨hr.1.le,hr.2.le⟩)) (fun r hr => hd r (hsub ⟨hr.1.le,hr.2.le⟩))
    (hρc.mono hsub) (fun r hr => hρpos r (hsub hr)) (fun r hr => hρd r (hsubo hr))
    (hKc.mono hsub) (fun i j => (hec n i j).mono hsub) (fun r hr => hKt r (hsubo hr))
    (fun i j r hr => het n i j r (hsubo hr)) (fun r hr => hsym r (hsubo hr))
    (fun r hr => hpos r (hsub hr)) (fun r hr => hKG r (hsubo hr))
    (fun i j r hr => hediv n i j r (hsubo hr)) (fun i j r hr => hp n i j r (hsubo hr))
    (fun r hr => hz r (hsubo hr)) (fun r hr => hzB r (hsubo hr))
    (fun i j r hr => heq n i j r (hsubo hr))
    (fun i => (hAint i).mono_set hsub) (fun i => (hFint n i).mono_set hsub)
  rw [hXdef n t ⟨h0s.trans hst, htT⟩, hXdef n s ⟨h0s, hst.trans htT⟩] at h
  have hevalt : extendPath T hT (X n) t = X n ⟨t, h0s.trans hst, htT⟩ :=
    congrArg (X n) (projIcc_of_mem hT ⟨h0s.trans hst, htT⟩)
  have hevals : extendPath T hT (X n) s = X n ⟨s, h0s, hst.trans htT⟩ :=
    congrArg (X n) (projIcc_of_mem hT ⟨h0s, hst.trans htT⟩)
  rw [hevalt, hevals] at h
  have hi := integral_eq_three_subinterval_paths T hT s t hst a b d (X n) (Y n) (Z n)
    (fun r => extendPath T hT a r *
      weightedMetricSum (ρ r) order (K r).operator (fun i j => value period (e n i j r)) +
      (ρ' r / ρ r) * weightedMetricLoss (ρ r) order (K r).operator (fun i j => value period (e n i j r)) +
      extendPath T hT d r * weightedForcingSum (ρ r) order (fun i j => forcing n i j r))
    (fun r hr => by rw [hb r (hsub hr), hXdef n r (hsub hr), hYdef n r (hsub hr), hZdef n r (hsub hr)])
  rw [hi] at h
  rw [← subinterval_inner_eq, subinterval_path_inner T hT s t h0s hst htT]
  exact h

end EulerPDEMajorantLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Full energy-order signed Gevrey bounds from genuine viscous mild solutions with continuous scalar coefficient majorants. -/

noncomputable section

namespace EulerMildMajorantEnergy

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerCylinderSobolevSpace EulerSobolevHeat EulerMetricHeatEnergy EulerFiniteMetricEnergy
  EulerSobolevMetricTransport EulerSobolevViscousEnergy EulerWeightedCylinderEnergy
  EulerRegularizedWordEquation EulerRegularizedWordTime EulerRegularizedForcingWord
  EulerRegularizedEnergyFamily EulerRegularizedMetricPaths EulerRegularizedTopBlocks
  EulerTransportL2Time EulerMetricPathConvergence EulerWeightedForcingTime EulerSobolevEnergyPaths
  EulerTimeLp EulerVolterraConvolution EulerPDEMajorantLimit EulerPacketWeights
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every full-order finite Gevrey word family of an actual viscous mild solution obeys the signed integral estimate with continuous scalar majorants on every subinterval.
The derivative and forcing limits are obtained from actual heat regularization; no energy inequality or differentiability of a zero norm is assumed. -/
theorem mild_majorized_energy_subinterval {α β : Type*} [Fintype α] [Fintype β] {q : ℕ} (hq : 3 ≤ q+1)
    (T : ℝ) (hT : 0 ≤ T) (s t : ℝ) (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4) (hw : ∀ i j, d i j ≤ q+1) (order : α → ℕ)
    (ν : ℝ) (hν : 0 < ν) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (R Rdot : C(Icc (0 : ℝ) T, ℝ)) (hR : ∀ r, 0 < R r)
    (hRd : ∀ r ∈ Ioo 0 T, HasDerivAt (extendPath T hT R) (extendPath T hT Rdot r) r)
    (K G : Icc (0 : ℝ) T → SmoothCoefficient period)
    (hK : Continuous (fun r => (K r).operator)) (hG : Continuous (fun r => (G r).operator))
    (Kdot : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (hKd : ∀ r ∈ Ioo 0 T, HasDerivAt (extendPath T hT (metricOperatorPath period T K hK))
      (extendPath T hT Kdot r) r)
    (hKsym : ∀ r x v v', ⟪(K r).coefficient x v,v'⟫_ℝ = ⟪v,(K r).coefficient x v'⟫_ℝ)
    (hKpos : ∀ r x v, c^2*‖v‖^2 ≤ ⟪(K r).coefficient x v,v⟫_ℝ)
    (hKG : ∀ r x v, (K r).coefficient x ((G r).coefficient x v) = v)
    (B : Icc (0 : ℝ) T → NNReal)
    (z u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (u₀ : SobolevSpace period (q+1)) (f p : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (hsol : ∀ r : Icc (0 : ℝ) T, u r = heatOperator period (q+1) (2*ν*r.val).toNNReal u₀ +
      ∫ v in (0 : ℝ)..r.val, heatKernel period q ν hν v (extendPath T hT f (r.val-v)))
    (hu : ∀ r, value period (u r) ∈ divergenceFreeSpace period κ m)
    (hp : ∀ r, value period (p r) ∈ gradientSpace period κ m)
    (hz : ∀ r, value period (z r) ∈ divergenceFreeSpace period κ m)
    (hzB : ∀ r, ∀ᵐ x ∂liftMeasure period, ‖value period (z r) x‖ ≤ B r)
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U))
    (hF : (fun r => truncateOperator period q (F r)) =ᵐ[timeMeasure T] extendPath T hT f)
    (hP : (fun r => truncateOperator period q (P r)) =ᵐ[timeMeasure T] extendPath T hT p)
    (a b k : C(Icc (0 : ℝ) T, ℝ))
    (ha : ∀ r, viscousGrowthCoefficient period (K r) (Kdot r) κ m c ν (B r) ≤ a r)
    (hb : ∀ r, Rdot r / R r = b r) (hk : ∀ r, ((K r).bound : ℝ) / c ≤ k r) :
    let A := transportL2Path period hq κ m T z
    let Kp := metricOperatorPath period T K hK
    let Gp := metricOperatorPath period T G hG
    let weights := fun i => gevreyWeightPath T R (order i)
    let x := weightedMetricPath T weights Kp (energyValueFamily period d w hw T u)
    let y := weightedMetricPath T (fun i => gevreyLossWeightPath T R (order i)) Kp
      (energyValueFamily period d w hw T u)
    let Z := weightedForcingTime T hT weights (forcingFamilyTime period d w hw T hT A Gp U F P)
    x ⟨t,h0s.trans hst,htT⟩ - x ⟨s,h0s,hst.trans htT⟩ ≤
      (∫ r in s..t, extendPath T hT a r * extendPath T hT x r) +
      (∫ r in s..t, extendPath T hT b r * extendPath T hT y r) +
      ∫ r in Icc s t, pathLp T hT k r * Z r ∂timeMeasure T := by
  let A := transportL2Path period hq κ m T z
  let Kp := metricOperatorPath period T K hK
  let Gp := metricOperatorPath period T G hG
  let weights := fun i => gevreyWeightPath T R (order i)
  let losses := fun i => gevreyLossWeightPath T R (order i)
  let E := fun n i j r => extendPath T hT (regularizedWordPath period (hw i j) n (w i j) T u) r
  let Q := fun n i j r => extendPath T hT (sourceWordPath period (hw i j) n (w i j) T p) r
  let H := fun n i j r => extendPath T hT (forcingWordPath period (hw i j) n (w i j) T A Gp u f p) r
  let Edot := fun n i j r => ν • jetLaplacian period (toJet period (E n i j r)) +
    extendPath T hT (sourceWordPath period (hw i j) n (w i j) T f) r
  let X := fun n => weightedMetricPath T weights Kp (regularizedValueFamily period d w hw n T u)
  let Y := fun n => weightedMetricPath T losses Kp (regularizedValueFamily period d w hw n T u)
  let Z := fun n => weightedForcingPath T weights (regularizedForcingFamily period d w hw n T A Gp u f p)
  have hAc (i : α) : IntegrableOn (fun r => weight (extendPath T hT R r) (order i) * extendPath T hT a r +
      (extendPath T hT Rdot r / extendPath T hT R r) * (order i : ℝ) * weight (extendPath T hT R r) (order i)) (Icc 0 T) := by
    have he : (fun r => weight (extendPath T hT R r) (order i) * extendPath T hT a r +
        (extendPath T hT Rdot r / extendPath T hT R r) * (order i : ℝ) * weight (extendPath T hT R r) (order i)) =
        (fun r => extendPath T hT (weights i) r * extendPath T hT a r +
          extendPath T hT b r * (order i : ℝ) * extendPath T hT (weights i) r) := by
      funext r
      change weight (R (projIcc 0 T hT r)) (order i) * a (projIcc 0 T hT r) +
        (Rdot (projIcc 0 T hT r) / R (projIcc 0 T hT r)) * (order i : ℝ) * weight (R (projIcc 0 T hT r)) (order i) = _
      rw [hb]
      rfl
    rw [he]
    exact coefficient_path_integrable T hT (weights i) a b (order i)
  have hFc (n : ℕ) (i : α) : IntegrableOn (fun r => weight (extendPath T hT R r) (order i) *
      (extendPath T hT k r * familyNorm (fun j => H n i j r))) (Icc 0 T) :=
    forcing_path_integrable period T hT (weights i) k (regularizedForcingFamily period d w hw n T A Gp u f p i)
  apply weighted_pde_majorized_subinterval_limit period hq T hT s t h0s hst htT order a b k
    (extendPath T hT R) (extendPath T hT Rdot) κ m
    (fun r => K (projIcc 0 T hT r)) (fun r => G (projIcc 0 T hT r)) E Edot Q H (extendPath T hT z)
    c ν (extendPath T hT Kdot) (fun r => B (projIcc 0 T hT r)) hc hν.le
    (extendPath_continuous T hT R).continuousOn (fun r _ => hR (projIcc 0 T hT r)) hRd
    (extendPath_continuous T hT Kp).continuousOn
    (fun n i j => ((valueOperator period 2).continuous.comp
      (extendPath_continuous T hT (regularizedWordPath period (hw i j) n (w i j) T u))).continuousOn)
    hKd (fun n i j r hr => regularized_word_hasDerivAt_clamped period (hw i j) n (w i j) ν hν T hT u₀ f u hsol r hr)
    (fun r _ => hKsym (projIcc 0 T hT r)) (fun r _ => hKpos (projIcc 0 T hT r))
    (fun r _ => hKG (projIcc 0 T hT r))
    (fun n i j r _ => regularized_word_divergenceFree period (hw i j) n (w i j) κ m
      (u (projIcc 0 T hT r)) (hu (projIcc 0 T hT r)))
    (fun n i j r _ => regularizedWordBlock_gradient period (hw i j) n (w i j) κ m
      (p (projIcc 0 T hT r)) (hp (projIcc 0 T hT r)))
    (fun r _ => hz (projIcc 0 T hT r)) (fun r _ => hzB (projIcc 0 T hT r))
    ?_ hAc hFc (fun r _ => ha (projIcc 0 T hT r))
    (fun r _ => hb (projIcc 0 T hT r)) (fun r _ => hk (projIcc 0 T hT r)) X Y Z
    (fun n r _ => regularized_metric_path_eq period d w hw n T hT order R K hK u r)
    (fun n r _ => regularized_loss_path_eq period d w hw n T hT order R K hK u r)
    (fun n r _ => regularized_forcing_path_eq period d w hw n T hT order R A Gp u f p r)
    _ _ _
    (weightedMetricPath_tendsto T weights Kp _ _ (regularizedValueFamily_tendsto period d w hw T u))
    (weightedMetricPath_tendsto T losses Kp _ _ (regularizedValueFamily_tendsto period d w hw T u))
    (regularizedWeightedForcing_tendsto period d w hw T hT weights A Gp u f p U F P hU hF hP)
  intro n i j r _
  have h := forcingWordPath_equation period (hw i j) n (w i j) T ν A Gp u f p (projIcc 0 T hT r)
  rw [transportL2Path_apply] at h
  exact h

end EulerMildMajorantEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual nonlinear correction mild solutions obey the full-order continuous scalar integral energy estimate. -/

noncomputable section

namespace EulerCorrectionMildEnergy

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyRestriction EulerCorrectionEnergyTime EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerMildMajorantEnergy EulerEnergyWordCoordinates
  EulerTimeLpSubintervalBound EulerTimeLp EulerVolterraConvolution EulerSobolevHeat EulerSobolevMaximalRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual continuous scalar right-hand side of the nonlinear correction energy estimate. -/
def correctionRhs {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (Rdot : C(Icc (0 : ℝ) T, ℝ)) (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) : C(Icc (0 : ℝ) T, ℝ) :=
  scalarEnergyRhs T (growthPath period S hN K e) (radiusLossPath R Rdot S.radius_pos)
    (ContinuousMap.const _ (K.multiplier period))
    (energyPath period N hN T R (K.operatorPath period) e)
    (lossPath period N hN T R (K.operatorPath period) e) (forcingMajorant period S hN K e)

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
    (S : SpatialBudget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period T hT D)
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
    ν hν D.κ D.direction K.c K.c_pos R Rdot S.radius_pos hRd K.metric D.metric.coefficient
    K.continuous hG K.derivative K.hasDeriv K.symmetric K.coercive K.inverse
    (fun τ => metricVelocityBound period K.c S.B0 (X τ)) (velocityPath period D e) e e₀ f p hsol he
    (pressurePath_gradient period hq Dlow e)
    (velocity_divergenceFree period D e hz he) (velocity_bound period S hN K e)
    U F P hU hF hP (growthPath period S hN K e) (radiusLossPath R Rdot S.radius_pos) k
    (growthPath_bound period S hN K e ν hν1) (fun _ => rfl)
    (fun τ => div_le_div_of_nonneg_right (K.bound_le τ) K.c_pos.le)
  have hforce := forcingMajorant_bound period S hN K hG e U hU
  have hk : ∀ τ, 0 ≤ k τ := fun _ => (K.constants_nonneg period S.B0 S.B0_nonneg).2.2
  exact scalar_rhs_subinterval T hT s t h0s hst htT
    (growthPath period S hN K e) (radiusLossPath R Rdot S.radius_pos) k X Y
    (forcingMajorant period S hN K e) hk
    (weightedCorrectionForcing period (by omega : 6 ≤ q+1) T hT D hG N hN R e U) hforce henergy

end EulerCorrectionMildEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Shrinking-radius Gevrey bootstrap from actual integral energy inequalities, including zero norms. -/

noncomputable section

namespace EulerIntegralEnergyBootstrap

open MeasureTheory Set Real EulerEnergyBootstrap
open scoped Topology

/-- An all-subinterval integral upper bound gives the genuine right Dini slope bound.
The energy itself need only be continuous, and may vanish. -/
theorem liminf_slope_le_of_integral (X A : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b))
    (hineq : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → X y - X x ≤ ∫ s in x..y, A s)
    (x : ℝ) (hx : x ∈ Ico a b) (r : ℝ) (hr : A x < r) :
    ∃ᶠ y in 𝓝[>] x, slope X x y < r := by
  let g : ℝ → ℝ := fun t => A (projIcc a b hab t).val
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hA).comp continuous_projIcc
  have hgx : g x = A x := by simp only [g, projIcc_of_mem hab ⟨hx.1, hx.2.le⟩]
  let H : ℝ → ℝ := fun t => ∫ s in x..t, g s
  have hd : HasDerivAt H (A x) x := by
    have h := (hg.integral_hasStrictDerivAt x x).hasDerivAt
    rwa [hgx] at h
  have hs := hd.hasDerivWithinAt (s := Ioi x) |>.limsup_slope_le' (lt_irrefl x) hr
  have he : ∀ᶠ y in 𝓝[>] x, slope X x y < r := by
    filter_upwards [hs, Ioc_mem_nhdsGT hx.2] with y hys hy
    have hxy := hineq x ⟨hx.1, hx.2.le⟩ y ⟨hx.1.trans hy.1.le, hy.2⟩ hy.1.le
    have hi : (∫ s in x..y, A s) = ∫ s in x..y, g s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le hy.1.le] at hs
      simp only [g, projIcc_of_mem hab ⟨hx.1.trans hs.1.le, hs.2.trans hy.2⟩]
    rw [hi] at hxy
    have hcomp : slope X x y ≤ slope H x y := by
      rw [slope_def_field, slope_def_field]
      simp only [H, intervalIntegral.integral_same, sub_zero]
      exact div_le_div_of_nonneg_right hxy (sub_nonneg.mpr hy.1.le)
    exact hcomp.trans_lt hys
  exact he.frequently

/-- The source's nonlinear shrinking-radius bootstrap closes directly from the all-subinterval integral energy bound. -/
theorem close_integral_energy_estimate
    (X A Y : ℝ → ℝ) (C B Δ r ρ₀ S R₀ : ℝ)
    (hC : 0 < C) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hr : 0 < r) (hρ : 0 < ρ₀) (hS : 0 ≤ S) (hR : 0 ≤ R₀)
    (hdecay : 2 * C * (B + Δ) * S ≤ ρ₀ / 2) (hscale : ρ₀ * R₀ ≤ 1)
    (hsmall : 2 * r * exp (3 * C * S) ≤ Δ / 2)
    (hcont : ContinuousOn X (Icc 0 S)) (hAcont : ContinuousOn A (Icc 0 S)) (hinit : X 0 ≤ 2 * r)
    (hint : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, s ≤ t → X t - X s ≤ ∫ u in s..t, A u)
    (hY : ∀ t ∈ Ico 0 S, 0 ≤ Y t)
    (hineq : ∀ t ∈ Ico 0 S,
      A t ≤ C * (X t + (X t) ^ 2 + r) +
        ((-2 * C * (B + Δ)) / (ρ₀ - 2 * C * (B + Δ) * t) +
          C * ((ρ₀ - 2 * C * (B + Δ) * t)⁻¹ + R₀) * (B + X t)) * Y t) :
    ∀ t ∈ Icc 0 S, X t ≤ 2 * r * exp (3 * C * t) ∧ X t ≤ Δ / 2 := by
  let F : ℝ → ℝ := fun t => 2 * r * exp (3 * C * t)
  have hF (t : ℝ) : HasDerivAt F (3 * C * F t) t := by
    have hlin : HasDerivAt (fun s : ℝ => 3 * C * s) (3 * C) t := by
      simpa using (hasDerivAt_id t).const_mul (3 * C)
    change HasDerivAt (fun s => 2 * r * exp (3 * C * s))
      (3 * C * (2 * r * exp (3 * C * t))) t
    exact (hlin.exp.const_mul (2 * r)).congr_deriv (by ring)
  have hFle (t : ℝ) (ht : t ∈ Icc 0 S) : F t ≤ Δ / 2 := by
    calc
      F t ≤ 2 * r * exp (3 * C * S) := by dsimp [F]; gcongr; exact ht.2
      _ ≤ _ := hsmall
  have hFp (t : ℝ) : 0 < F t := by dsimp [F]; positivity
  have hFbase (t : ℝ) (ht : 0 ≤ t) : 2 * r ≤ F t := by
    have he : 1 ≤ exp (3 * C * t) := one_le_exp_iff.mpr (by positivity)
    dsimp [F]
    nlinarith
  have hbound : ∀ t ∈ Icc 0 S, X t ≤ F t := by
    apply image_le_of_liminf_slope_right_lt_deriv_boundary hcont
      (fun t ht r hr => liminf_slope_le_of_integral X A 0 S hS hAcont hint t ht r hr)
    · simpa only [F, mul_zero, exp_zero, mul_one] using hinit
    · exact hF
    · intro t ht hXF
      have htc : t ∈ Icc 0 S := ⟨ht.1, ht.2.le⟩
      have hrad := radius_bounds C B Δ ρ₀ S R₀ hC.le hB hΔ.le hρ hS hR hdecay hscale t htc
      have hloss := shrinking_radius_cancels_loss C B Δ _ R₀ (X t)
        hC.le hB hΔ.le hrad.2.1 hR hrad.2.2 (by rw [hXF]; linarith [hFle t htc])
      have hlossY := mul_nonpos_of_nonpos_of_nonneg hloss (hY t ht)
      have hmain := hineq t ht
      have hFt := hFp t
      have hFΔ := hFle t htc
      have hFr := hFbase t ht.1
      rw [hXF] at hmain hlossY
      have hFsq : (F t) ^ 2 ≤ F t := by nlinarith
      have hCsq := mul_le_mul_of_nonneg_left hFsq hC.le
      have hCr := mul_le_mul_of_nonneg_left hFr hC.le
      have hpos := mul_pos hC hFt
      nlinarith
  intro t ht
  exact ⟨hbound t ht, (hbound t ht).trans (hFle t ht)⟩

end EulerIntegralEnergyBootstrap
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual correction energy right-hand side has the scalar shrinking-radius form, including its exact zero initial trace. -/

noncomputable section

namespace EulerCorrectionEnergyScalar

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCorrectionOperators EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerCorrectionMildEnergy
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerNonlinearEnergyConstants EulerTimeLpSubintervalBound
  EulerTimeLp EulerVolterraConvolution EulerSobolevHeat EulerGevreyMetricComparison EulerGevreyDifferentiatedEquation
  EulerWeightedCylinderEnergy EulerFiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual scalar correction right-hand side is bounded by the source's nonlinear shrinking-radius expression. -/
theorem correctionRhs_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) T)} {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : SpatialBudget period hq D N R) (hN : N+6 ≤ q+1) {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (Rdot : C(Icc (0 : ℝ) T, ℝ)) (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (t : Icc (0 : ℝ) T) :
    let X := energyPath period N hN T R (K.operatorPath period) e t
    let Y := lossPath period N hN T R (K.operatorPath period) e t
    let C := combinedConstant period S K
    correctionRhs period S hN K Rdot e t ≤ C*(X+X^2+S.residual)+
      (Rdot t/R t+C*((R t)⁻¹+S.Rc)*(S.B0+X))*Y := by
  obtain ⟨hg0,hg1,hk⟩ := K.constants_nonneg period S.B0 S.B0_nonneg
  exact actual_scalar_bound period (K.growth0 period S.B0) (K.growth1 period) (K.multiplier period)
    S.B S.M S.B0 S.B1 S.A0 S.A2 K.c S.Rc (R t) S.residual
    (energyPath period N hN T R (K.operatorPath period) e t)
    (lossPath period N hN T R (K.operatorPath period) e t) (Rdot t/R t)
    hg0 hg1 hk S.B_nonneg (zero_le_one.trans S.M_one_le) S.B0_nonneg S.B1_nonneg S.A0_nonneg S.A2_nonneg K.c_pos
    S.Rc_nonneg (S.radius_pos t) S.residual_pos.le (energy_nonneg period S hN K e t) (loss_nonneg period S hN K e t)

/-- Zero is exactly zero in the genuine finite metric energy. -/
theorem energyNorm_zero {q : ℕ} (N : ℕ) (hN : N+6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) : energyNorm period N hN ρ K (0 : SobolevSpace period q) = 0 := by
  unfold energyNorm weightedMetricSum
  apply Finset.sum_eq_zero
  intro I _
  have hzero : energyValues period 6 N hN (0 : SobolevSpace period q) I = fun _ => 0 := by
    funext a
    rw [← energyWordOperator_apply, map_zero]
  rw [hzero]
  simp [familyMetricNorm, familyEnergy]

/-- The actual zero-initial mild formula has zero trace, without a separately assumed initial-value identity. -/
theorem zero_mild_trace {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T, e t = heatOperator period (q+1) (2*ν*t.val).toNNReal 0 +
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    e ⟨0,le_rfl,hT⟩ = 0 := by
  have h := hsol ⟨0,le_rfl,hT⟩
  simpa only [map_zero, intervalIntegral.integral_same, add_zero] using h

/-- A prescribed affine radius has its genuine time derivative at every interior point after clamped extension. -/
theorem affine_radius_derivative (T : ℝ) (hT : 0 ≤ T) (R Rdot : C(Icc (0 : ℝ) T, ℝ))
    (ρ0 A : ℝ) (hR : ∀ t, R t = ρ0-A*t.val) (hRdot : ∀ t, Rdot t = -A)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT R) (extendPath T hT Rdot t) t := by
  have hm : HasDerivAt (fun r : ℝ => A*r) A t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul A
  have ha : HasDerivAt (fun r : ℝ => ρ0-A*r) (-A) t := HasDerivAt.const_sub ρ0 hm
  have he : extendPath T hT R =ᶠ[𝓝 t] fun r => ρ0-A*r := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    change R (projIcc 0 T hT r) = _
    rw [projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩]
    exact hR ⟨r,hr.1.le,hr.2.le⟩
  exact (ha.congr_of_eventuallyEq he).congr_deriv (hRdot (projIcc 0 T hT t)).symm

end EulerCorrectionEnergyScalar
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear viscous correction closes its shrinking-radius Gevrey bootstrap from the constructed mild equation. -/

noncomputable section

namespace EulerCorrectionEnergyBootstrap

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerCorrectionMildEnergy EulerCorrectionEnergyScalar
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerTimeLp EulerVolterraConvolution EulerSobolevHeat
  EulerIntegralEnergyBootstrap
open scoped Topology

/-- Increasing the single scalar coefficient preserves the signed radius term in the genuine energy estimate. -/
theorem raise_energy_constant (C0 C X Y r b R B : ℝ) (hC : C0 ≤ C)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hr : 0 ≤ r) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    C0*(X+X^2+r)+(b+C0*R*(B+X))*Y ≤ C*(X+X^2+r)+(b+C*R*(B+X))*Y := by
  have h1 := mul_le_mul_of_nonneg_right hC (add_nonneg (add_nonneg hX (sq_nonneg X)) hr)
  have h2 := mul_le_mul_of_nonneg_right hC (mul_nonneg (mul_nonneg hR (add_nonneg hB hX)) hY)
  nlinarith only [h1,h2]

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
    (S : SpatialBudget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period T hT D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period S K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(S.B0+Δ)*T ≤ ρ0/2) (hscale : ρ0*S.Rc ≤ 1)
    (hsmall : 2*S.residual*Real.exp (3*C*T) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(S.B0+Δ)*t.val)
    (hRdot : ∀ t, Rdot t = -2*C*(S.B0+Δ))
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      e t = heatOperator period (q+1) (2*ν*t.val).toNNReal 0 +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e) (t.val-r)))
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∀ t : Icc (0 : ℝ) T,
      energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ 2*S.residual*Real.exp (3*C*t.val) ∧
      energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ Δ/2 := by
  let X := energyPath period N hN T R (K.operatorPath period) e
  let Y := lossPath period N hN T R (K.operatorPath period) e
  let A := correctionRhs period S hN K Rdot e
  have hCp : 0 < C := (combinedConstant_pos period S K).trans_le hC
  have hRd : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath T hT R) (extendPath T hT Rdot t) t := by
    intro t ht
    exact affine_radius_derivative T hT R Rdot ρ0 (2*C*(S.B0+Δ)) hR
      (fun τ => (hRdot τ).trans (by ring)) t ht
  have hinit : extendPath T hT X 0 ≤ 2*S.residual := by
    have he0 := zero_mild_trace period ν hν T hT
      (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e) e hsol
    change X (projIcc 0 T hT 0) ≤ _
    rw [projIcc_of_mem hT ⟨le_rfl,hT⟩]
    change energyPath period N hN T R (K.operatorPath period) e ⟨0,le_rfl,hT⟩ ≤ _
    rw [energyPath_apply,he0,energyNorm_zero]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) S.residual_pos.le
  have hint : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      extendPath T hT X t-extendPath T hT X s ≤ ∫ r in s..t, extendPath T hT A r := by
    intro s hs t ht hst
    have h := correction_mild_integral period hq T hT D KG KL KQ hGq hLq hQq hG N hN R Rdot S K hRd
      ν hν hν1 0 e hsol hz he s t hs.1 hst ht.2
    change X (projIcc 0 T hT t)-X (projIcc 0 T hT s) ≤ _
    rw [projIcc_of_mem hT ht,projIcc_of_mem hT hs]
    exact h
  have hineq : ∀ t ∈ Ico (0 : ℝ) T,
      extendPath T hT A t ≤ C*(extendPath T hT X t+(extendPath T hT X t)^2+S.residual)+
        ((-2*C*(S.B0+Δ))/(ρ0-2*C*(S.B0+Δ)*t)+
          C*((ρ0-2*C*(S.B0+Δ)*t)⁻¹+S.Rc)*(S.B0+extendPath T hT X t))*extendPath T hT Y t := by
    intro t ht
    let τ : Icc (0 : ℝ) T := ⟨t,ht.1,ht.2.le⟩
    have h := correctionRhs_bound period S hN K Rdot e τ
    have h' := raise_energy_constant (combinedConstant period S K) C (X τ) (Y τ) S.residual
      (Rdot τ/R τ) ((R τ)⁻¹+S.Rc) S.B0 hC (energy_nonneg period S hN K e τ)
      (loss_nonneg period S hN K e τ) S.residual_pos.le
      (add_nonneg (inv_nonneg.mpr (S.radius_pos τ).le) S.Rc_nonneg) S.B0_nonneg
    have hh := h.trans h'
    change A (projIcc 0 T hT t) ≤ C*(X (projIcc 0 T hT t)+(X (projIcc 0 T hT t))^2+S.residual)+
      ((-2*C*(S.B0+Δ))/(ρ0-2*C*(S.B0+Δ)*t)+C*((ρ0-2*C*(S.B0+Δ)*t)⁻¹+S.Rc)*
        (S.B0+X (projIcc 0 T hT t)))*Y (projIcc 0 T hT t)
    rw [projIcc_of_mem hT ⟨ht.1,ht.2.le⟩]
    simpa only [hR τ,hRdot τ] using hh
  have hclosed := close_integral_energy_estimate (extendPath T hT X) (extendPath T hT A) (extendPath T hT Y)
    C S.B0 Δ S.residual ρ0 T S.Rc hCp S.B0_nonneg hΔ hΔ1 S.residual_pos hρ0 hT S.Rc_nonneg hdecay hscale hsmall
    (extendPath_continuous T hT X).continuousOn (extendPath_continuous T hT A).continuousOn hinit hint
    (fun t _ => loss_nonneg period S hN K e (projIcc 0 T hT t)) hineq
  intro t
  have h := hclosed t.val t.property
  change X (projIcc 0 T hT t.val) ≤ _ ∧ X (projIcc 0 T hT t.val) ≤ _ at h
  rw [projIcc_of_mem hT t.property] at h
  simpa only [X,energyPath_apply] using h

end EulerCorrectionEnergyBootstrap
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual correction coefficient data restricted along continuous time maps. -/

noncomputable section

namespace EulerCorrectionOperators

open Set EulerCylinderSobolevSpace EulerSpatialSobolevInverse EulerSobolevCoefficientPressure
  EulerQuadraticSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Restrict the actual spatial coefficient and its jet along a continuous parameter map. -/
def CoefficientPath.comp {q : ℕ} {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    (A : CoefficientPath period q T) (f : C(U,T)) : CoefficientPath period q U where
  coefficient t := A.coefficient (f t)
  jet t := A.jet (f t)
  continuous := A.continuous.comp f.continuous

/-- Restrict every actual coefficient, background field, and residual along the same time map. -/
def CorrectionData.comp {q : ℕ} {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    (D : CorrectionData period q T) (f : C(U,T)) : CorrectionData period q U where
  κ := D.κ
  direction := D.direction
  scale_bound := D.scale_bound
  direction_bound := D.direction_bound
  metric := D.metric.comp period f
  coercivity := D.coercivity
  coercivity_pos := D.coercivity_pos
  metric_pos t := D.metric_pos (f t)
  linear := D.linear.comp period f
  quadratic i := (D.quadratic i).comp period f
  approximation := D.approximation.comp f
  residual := D.residual.comp f

/-- The restricted correction source is the original actual source at the restricted time. -/
theorem CorrectionData.comp_source {q : ℕ} {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    (D : CorrectionData period q T) (f : C(U,T)) (hq : 6 ≤ q)
    (t : U) (u : SobolevSpace period (q+1)) :
    ((D.comp period f).coefficients period hq).apply t u =
      (D.coefficients period hq).apply (f t) u := rfl

/-- Restricting the concrete data gives precisely the same nonlinear mild equation on a shorter interval. -/
theorem CorrectionData.comp_quadraticDuhamel {q : ℕ} (hq : 6 ≤ q)
    (ν : ℝ) (hν : 0 < ν) {T S : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S)
    (D : CorrectionData period q (Icc (0 : ℝ) S))
    (u₀ : SobolevSpace period (q+1)) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (t : Icc (0 : ℝ) T) :
    quadraticDuhamel period ν hν hT le_rfl
        ((D.comp period (timeInclusion hTS)).coefficients period hq) u₀ u t =
      quadraticDuhamel period ν hν hT hTS (D.coefficients period hq) u₀ u t := rfl

end EulerCorrectionOperators
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine coefficient and metric budgets persist under restriction to a partial time interval. -/

noncomputable section

namespace EulerCorrectionBudgetRestriction

open Set EulerCorrectionOperators EulerCorrectionEnergyData EulerQuadraticSource EulerVolterraConvolution
open scoped Topology

/-- Clamped restriction agrees with the original continuous path at every time in the shorter interval. -/
theorem extend_restriction_eq {E : Type*} [NormedAddCommGroup E] {T S : ℝ}
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hTS : T ≤ S) (f : C(Icc (0 : ℝ) S,E))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    extendPath T hT (f.comp (timeInclusion hTS)) t = extendPath S hS f t := by
  unfold extendPath
  simp only [projIcc_of_mem _ ht, projIcc_of_mem _ (show t ∈ Icc 0 S from ⟨ht.1,ht.2.trans hTS⟩)]
  rfl

/-- Restriction of a genuine time derivative gives the same genuine derivative in the shorter interval. -/
theorem hasDerivAt_restriction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (hTS : T ≤ S)
    (f f' : C(Icc (0 : ℝ) S,E))
    (hf : ∀ t ∈ Ioo 0 S, HasDerivAt (extendPath S hS f) (extendPath S hS f' t) t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT (f.comp (timeInclusion hTS)))
      (extendPath T hT (f'.comp (timeInclusion hTS)) t) t := by
  rw [extend_restriction_eq hT hS hTS f' t ⟨ht.1.le,ht.2.le⟩]
  apply (hf t ⟨ht.1,ht.2.trans_le hTS⟩).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact extend_restriction_eq hT hS hTS f r ⟨hr.1.le,hr.2.le⟩

variable (period : ℝ) [Fact (0 < period)]

/-- Every concrete spatial budget restricts with exactly the same numerical constants. -/
def SpatialBudget.restrict {q : ℕ} {T S : ℝ} {hq : 6 ≤ q+1}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) S)} {N : ℕ} {R : C(Icc (0 : ℝ) S,ℝ)}
    (B : SpatialBudget period hq D N R) (hTS : T ≤ S) :
    SpatialBudget period hq (D.comp period (timeInclusion hTS)) N (R.comp (timeInclusion hTS)) where
  Rc := B.Rc
  M := B.M
  B := B.B
  B0 := B.B0
  B1 := B.B1
  A0 := B.A0
  A2 := B.A2
  residual := B.residual
  Rc_nonneg := B.Rc_nonneg
  M_one_le := B.M_one_le
  B_nonneg := B.B_nonneg
  B0_nonneg := B.B0_nonneg
  B1_nonneg := B.B1_nonneg
  A0_nonneg := B.A0_nonneg
  A2_nonneg := B.A2_nonneg
  residual_pos := B.residual_pos
  radius_pos t := B.radius_pos (timeInclusion hTS t)
  inverse_five t := B.inverse_five (timeInclusion hTS t)
  inverse_six t := B.inverse_six (timeInclusion hTS t)
  radius_small t := B.radius_small (timeInclusion hTS t)
  metric_derivatives t := B.metric_derivatives (timeInclusion hTS t)
  metric_base t := B.metric_base (timeInclusion hTS t)
  background t := B.background (timeInclusion hTS t)
  background_derivative t := B.background_derivative (timeInclusion hTS t)
  linear t := B.linear (timeInclusion hTS t)
  quadratic t := B.quadratic (timeInclusion hTS t)
  residual_bound t := B.residual_bound (timeInclusion hTS t)

/-- The actual inverse metric and its genuine derivative restrict with unchanged numerical budgets. -/
def MetricBudget.restrict {q : ℕ} {T S : ℝ} {hS : 0 ≤ S}
    {D : CorrectionData period (q+1) (Icc (0 : ℝ) S)}
    (K : MetricBudget period S hS D) (hT : 0 ≤ T) (hTS : T ≤ S) :
    MetricBudget period T hT (D.comp period (timeInclusion hTS)) where
  metric t := K.metric (timeInclusion hTS t)
  continuous := K.continuous.comp (timeInclusion hTS).continuous
  derivative := K.derivative.comp (timeInclusion hTS)
  hasDeriv t ht := hasDerivAt_restriction hT hS hTS (K.operatorPath period) K.derivative K.hasDeriv t ht
  c := K.c
  c_pos := K.c_pos
  symmetric t := K.symmetric (timeInclusion hTS t)
  coercive t := K.coercive (timeInclusion hTS t)
  inverse t := K.inverse (timeInclusion hTS t)
  bound := K.bound
  first := K.first
  time := K.time
  bound_nonneg := K.bound_nonneg
  first_nonneg := K.first_nonneg
  time_nonneg := K.time_nonneg
  bound_le t := K.bound_le (timeInclusion hTS t)
  first_le t := K.first_le (timeInclusion hTS t)
  time_le t := K.time_le (timeInclusion hTS t)

end EulerCorrectionBudgetRestriction
end
end EulerChunkUnit

section EulerChunkUnit

/-! Equivalence between genuine gained-derivative and ordinary heat-Duhamel solution formulas. -/

noncomputable section

namespace EulerGainedMildFormula

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerVolterraConvolution EulerDuhamelDifferentiation EulerMildEquationBridge
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Forgetting a top derivative is injective on the actual compatible Sobolev arrays. -/
theorem truncate_injective (q : ℕ) : Function.Injective (truncateOperator period q) := by
  intro u v h
  apply value_injective period
  exact congrArg (value period (q := q)) h

/-- The genuine heat-plus-gained-Duhamel construction as an actual continuous Sobolev path. -/
def mildPath (q : ℕ) (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period (q+1)) :=
  freeHeatPath period (q+1) ν T u₀ +
    convolution T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
      (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
      (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
      (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f

/-- The actual gained mild path has the original singular-kernel integral formula. -/
theorem mildPath_apply (q : ℕ) (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (t : Icc (0 : ℝ) T) :
    mildPath period q ν hν T hT u₀ f t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)) := by
  change heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+_ = _
  rw [convolution_eq_interval T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
    (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
    (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t]

/-- The lower Sobolev restriction of the genuine gained path is precisely ordinary Duhamel evolution. -/
theorem mildPath_truncate (q : ℕ) (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (t : Icc (0 : ℝ) T) :
    truncateOperator period q (mildPath period q ν hν T hT u₀ f t) =
      heatFlow period q ν t.val (truncateOperator period q u₀)+duhamel period ν T hT f t.val := by
  change truncateOperator period q (heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+_) = _
  rw [map_add,truncate_heatOperator,truncate_heatConvolution]
  rfl

/-- The actual complete high-order path satisfies the singular mild formula exactly when its restriction satisfies ordinary Duhamel. -/
theorem gained_mild_iff (q : ℕ) (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    (∀ t : Icc (0 : ℝ) T, u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) ↔
    (∀ t : Icc (0 : ℝ) T, truncateOperator period q (u t) =
      heatFlow period q ν t.val (truncateOperator period q u₀)+duhamel period ν T hT f t.val) := by
  constructor
  · intro h t
    have he : u t = mildPath period q ν hν T hT u₀ f t :=
      (h t).trans (mildPath_apply period q ν hν T hT u₀ f t).symm
    exact (congrArg (truncateOperator period q) he).trans (mildPath_truncate period q ν hν T hT u₀ f t)
  · intro h t
    have he : u t = mildPath period q ν hν T hT u₀ f t :=
      truncate_injective period q ((h t).trans (mildPath_truncate period q ν hν T hT u₀ f t).symm)
    exact he.trans (mildPath_apply period q ν hν T hT u₀ f t)

end EulerGainedMildFormula
end
end EulerChunkUnit

section EulerChunkUnit

/-! A uniform positive restart time for bounded data in the actual viscous Sobolev equation. -/

noncomputable section

namespace EulerUniformHeatLocal

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerQuadraticSource
open scoped Topology

/-- A translated compact time window inside the prescribed coefficient interval. -/
def timeWindow {S : ℝ} (a T : ℝ) (ha : 0 ≤ a) (haT : a+T ≤ S) :
    C(Icc (0 : ℝ) T, Icc (0 : ℝ) S) where
  toFun t := ⟨a+t.val, by linarith [t.property.1], by linarith [t.property.2]⟩
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _

/-- The mass of the actual parabolic kernel bound is monotone in nonnegative time. -/
theorem parabolic_mass_mono (ν s t : ℝ) (hst : s ≤ t) :
    s + 2 * parabolicConstant ν * Real.sqrt s ≤ t + 2 * parabolicConstant ν * Real.sqrt t := by
  have hC := parabolicConstant_nonneg ν
  have hroot := Real.sqrt_le_sqrt hst
  nlinarith

variable (period : ℝ) [Fact (0 < period)]

/-- Uniformly bounded initial Sobolev data have genuine local solutions on every time window of one fixed positive length.
The length depends only on the compact coefficient bounds and the data bound, not on the restart time or state. -/
theorem exists_uniform_restart_time (q : ℕ) (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 < S)
    (R : ℝ) (hR : 0 ≤ R)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ S ∧
      ∀ (a T : ℝ) (ha : 0 ≤ a) (hT : 0 ≤ T) (haT : a+T ≤ S), T ≤ δ →
        ∀ u₀ : SobolevSpace period (q+1), ‖u₀‖ ≤ R →
          ∃ u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
            ‖u‖ ≤ R+1 ∧ u ⟨0, le_rfl, hT⟩ = u₀ ∧
            ∀ t : Icc (0 : ℝ) T, u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
              ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
                (C.apply (timeWindow a T ha haT (projIcc 0 T hT (t.val-r)))
                  (u (projIcc 0 T hT (t.val-r)))) := by
  have hR1 : 0 ≤ R+1 := by linarith
  obtain ⟨δ, hδ, hδS, hb, hl⟩ := exists_positive_time_budget ν
    (C.ballBound (R+1)) (C.ballLipschitz (R+1)) 1 S (by norm_num) hS
  refine ⟨δ, hδ, hδS, ?_⟩
  intro a T ha hT haT hTδ u₀ hu₀
  let D := C.comp (timeWindow a T ha haT)
  have hmass := parabolic_mass_mono ν T δ hTδ
  have hM := C.ballBound_nonneg (R+1) hR1
  have hL := C.ballLipschitz_nonneg (R+1) hR1
  have hbudget : ‖u₀‖ + (T+2*parabolicConstant ν*Real.sqrt T)*C.ballBound (R+1) ≤ R+1 := by
    have hh := mul_le_mul_of_nonneg_right hmass hM
    linarith
  have hsmall : (T+2*parabolicConstant ν*Real.sqrt T)*C.ballLipschitz (R+1) < 1 :=
    (mul_le_mul_of_nonneg_right hmass hL).trans_lt hl
  obtain ⟨u, hu, hsol⟩ := exists_viscous_mild_solution period q ν hν T hT u₀ D.apply D.continuous
    (R+1) (C.ballBound (R+1)) (C.ballLipschitz (R+1)) hR1 hM hL
    (fun t x hx => C.apply_bound (R+1) hR1 (timeWindow a T ha haT t) x hx)
    (fun t x y hx hy => C.apply_sub_bound (R+1) hR1 (timeWindow a T ha haT t) x y hx hy)
    hbudget hsmall
  refine ⟨u, hu, ?_, hsol⟩
  have hzero := hsol ⟨0, le_rfl, hT⟩
  simpa only [mul_zero, Real.toNNReal_zero, heatOperator_zero, intervalIntegral.integral_same, add_zero] using hzero

end EulerUniformHeatLocal
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact pasting of actual continuous solution paths on adjacent compact time intervals. -/

noncomputable section

namespace EulerTimePathGluing

open Set EulerVolterraConvolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The literal adjacent-interval pasting of two actual clamped paths. -/
def glueFunction (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E)) (t : ℝ) : E :=
  if t ≤ a then extendPath a ha u t else extendPath b hb v (t-a)

/-- Matching endpoint traces are exactly the equality needed by the clamped pasting. -/
theorem endpoint_match (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) :
    extendPath a ha u a = extendPath b hb v 0 := by
  simpa only [extendPath, projIcc_of_mem ha ⟨ha,le_rfl⟩, projIcc_of_mem hb ⟨le_rfl,hb⟩] using hmatch

/-- Matching actual endpoint traces make the pasted path continuous. -/
theorem glueFunction_continuous (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) : Continuous (glueFunction a b ha hb u v) := by
  apply Continuous.if_le (extendPath_continuous a ha u)
    ((extendPath_continuous b hb v).comp (continuous_id.sub continuous_const)) continuous_id continuous_const
  intro t ht
  change t = a at ht
  subst t
  change extendPath a ha u a = extendPath b hb v (a-a)
  rw [sub_self]
  exact endpoint_match a b ha hb u v hmatch

/-- The actual continuous path on the union of the two adjacent time intervals. -/
def gluePath (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) : C(Icc (0 : ℝ) (a+b), E) :=
  ⟨fun t => glueFunction a b ha hb u v t.val, (glueFunction_continuous a b ha hb u v hmatch).comp continuous_subtype_val⟩

/-- The pasted function preserves the original solution before the restart time. -/
theorem glueFunction_left (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E)) (t : ℝ) (ht : t ≤ a) :
    glueFunction a b ha hb u v t = extendPath a ha u t := if_pos ht

/-- The pasted function is the restarted solution after its matching endpoint. -/
theorem glueFunction_right (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (t : ℝ) (ht : a ≤ t) :
    glueFunction a b ha hb u v t = extendPath b hb v (t-a) := by
  by_cases hta : t ≤ a
  · have he : t = a := le_antisymm hta ht
    subst t
    rw [glueFunction_left a b ha hb u v a le_rfl, sub_self]
    exact endpoint_match a b ha hb u v hmatch
  · exact if_neg hta

/-- On the old interval the actual clamped union path is identical to the old clamped path. -/
theorem gluePath_left (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (t : ℝ) (ht : t ∈ Icc 0 a) :
    extendPath (a+b) (add_nonneg ha hb) (gluePath a b ha hb u v hmatch) t = extendPath a ha u t := by
  have htu : t ∈ Icc 0 (a+b) := ⟨ht.1, by linarith [ht.2]⟩
  change glueFunction a b ha hb u v (projIcc 0 (a+b) (add_nonneg ha hb) t).val = _
  rw [projIcc_of_mem (add_nonneg ha hb) htu]
  exact glueFunction_left a b ha hb u v t ht.2

/-- On the new interval the actual clamped union path is identical to the elapsed-time restart path. -/
theorem gluePath_right (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (t : ℝ) (ht : t ∈ Icc 0 b) :
    extendPath (a+b) (add_nonneg ha hb) (gluePath a b ha hb u v hmatch) (a+t) = extendPath b hb v t := by
  have htu : a+t ∈ Icc 0 (a+b) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  change glueFunction a b ha hb u v (projIcc 0 (a+b) (add_nonneg ha hb) (a+t)).val = _
  rw [projIcc_of_mem (add_nonneg ha hb) htu, glueFunction_right a b ha hb u v hmatch (a+t) (by linarith [ht.1]), add_sub_cancel_left]

/-- The actual pasted path is bounded by any common uniform bound for its two pieces. -/
theorem gluePath_norm_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (R : ℝ) (hR : 0 ≤ R)
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) : ‖gluePath a b ha hb u v hmatch‖ ≤ R := by
  apply (ContinuousMap.norm_le _ hR).mpr
  intro t
  change ‖if t.val ≤ a then extendPath a ha u t.val else extendPath b hb v (t.val-a)‖ ≤ R
  split
  · exact (extendPath_norm_le a ha u t.val).trans hu
  · exact (extendPath_norm_le b hb v (t.val-a)).trans hv

end EulerTimePathGluing
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact pasting of genuine heat-Duhamel solutions on adjacent time intervals. -/

noncomputable section

namespace EulerDuhamelPasting

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerVolterraConvolution EulerDuhamelDifferentiation EulerHeatRestart EulerTimePathGluing
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual Duhamel integrals agree whenever their source fields agree on the integration interval. -/
theorem duhamel_congr_initial {q : ℕ} (ν T1 T2 : ℝ) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (f1 : C(Icc (0 : ℝ) T1, SobolevSpace period q))
    (f2 : C(Icc (0 : ℝ) T2, SobolevSpace period q)) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ r ∈ Icc 0 t, extendPath T1 hT1 f1 r = extendPath T2 hT2 f2 r) :
    duhamel period ν T1 hT1 f1 t = duhamel period ν T2 hT2 f2 t := by
  unfold duhamel
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  exact congrArg (heatFlow period q ν (t-r)) (hf r hr)

/-- The exact inhomogeneous heat restart identity in elapsed time. -/
theorem inhomogeneous_restart_shifted {q : ℕ} (ν : ℝ) (hν : 0 ≤ ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u₀ : SobolevSpace period q) (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    heatFlow period q ν (a+t) u₀+duhamel period ν T hT f (a+t) =
      heatFlow period q ν t (heatFlow period q ν a u₀+duhamel period ν T hT f a)+
        ∫ r in (0 : ℝ)..t, heatFlow period q ν (t-r) (extendPath T hT f (a+r)) := by
  rw [map_add, heatFlow_semigroup period ν hν t a ht ha,
    duhamel_restart_shifted period ν hν T hT f a t ha ht]
  have he : t+a = a+t := add_comm _ _
  rw [he]
  abel

/-- The elapsed-time part of a genuine Duhamel integral is the restarted source integral. -/
theorem shifted_source_integral {q : ℕ} (ν a b T : ℝ) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (g : C(Icc (0 : ℝ) b, SobolevSpace period q)) (t : ℝ) (ht : t ∈ Icc 0 b)
    (hfg : ∀ r ∈ Icc 0 b, extendPath T hT f (a+r) = extendPath b hb g r) :
    (∫ r in (0 : ℝ)..t, heatFlow period q ν (t-r) (extendPath T hT f (a+r))) =
      duhamel period ν b hb g t := by
  unfold duhamel
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  exact congrArg (heatFlow period q ν (t-r)) (hfg r ⟨hr.1,hr.2.trans ht.2⟩)

/-- The literal pasting of two actual mild solutions solves the complete Duhamel equation on their union. -/
theorem glue_ordinary_mild {q : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, SobolevSpace period q))
    (v : C(Icc (0 : ℝ) b, SobolevSpace period q))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩)
    (f : C(Icc (0 : ℝ) (a+b), SobolevSpace period q))
    (f1 : C(Icc (0 : ℝ) a, SobolevSpace period q))
    (f2 : C(Icc (0 : ℝ) b, SobolevSpace period q)) (u₀ : SobolevSpace period q)
    (hF1 : ∀ r ∈ Icc 0 a, extendPath (a+b) (add_nonneg ha hb) f r = extendPath a ha f1 r)
    (hF2 : ∀ r ∈ Icc 0 b, extendPath (a+b) (add_nonneg ha hb) f (a+r) = extendPath b hb f2 r)
    (hsolu : ∀ t : Icc (0 : ℝ) a, u t = heatFlow period q ν t.val u₀+duhamel period ν a ha f1 t.val)
    (hsolv : ∀ t : Icc (0 : ℝ) b, v t = heatFlow period q ν t.val (u ⟨a,ha,le_rfl⟩)+duhamel period ν b hb f2 t.val) :
    ∀ t : Icc (0 : ℝ) (a+b), gluePath a b ha hb u v hmatch t =
      heatFlow period q ν t.val u₀+duhamel period ν (a+b) (add_nonneg ha hb) f t.val := by
  intro t
  by_cases hta : t.val ≤ a
  · have hf := duhamel_congr_initial period ν a (a+b) ha (add_nonneg ha hb) f1 f t.val t.property.1
      (fun r hr => (hF1 r ⟨hr.1,hr.2.trans hta⟩).symm)
    calc
      _ = extendPath a ha u t.val := glueFunction_left a b ha hb u v t.val hta
      _ = u ⟨t.val,t.property.1,hta⟩ := congrArg u (projIcc_of_mem ha ⟨t.property.1,hta⟩)
      _ = heatFlow period q ν t.val u₀+duhamel period ν a ha f1 t.val := hsolu _
      _ = _ := congrArg (fun x => heatFlow period q ν t.val u₀+x) hf
  · have hat : a ≤ t.val := (lt_of_not_ge hta).le
    let r := t.val-a
    have hr : r ∈ Icc 0 b := ⟨sub_nonneg.mpr hat, by dsimp [r]; linarith [t.property.2]⟩
    have htval : a+r = t.val := by dsimp [r]; ring
    have hf := duhamel_congr_initial period ν a (a+b) ha (add_nonneg ha hb) f1 f a ha
      (fun x hx => (hF1 x hx).symm)
    have hua : u ⟨a,ha,le_rfl⟩ = heatFlow period q ν a u₀+duhamel period ν (a+b) (add_nonneg ha hb) f a :=
      (hsolu _).trans (congrArg (fun x => heatFlow period q ν a u₀+x) hf)
    have hrestart := inhomogeneous_restart_shifted period ν hν (a+b) (add_nonneg ha hb) f u₀ a r ha hr.1
    have hs := shifted_source_integral period ν a b (a+b) hb (add_nonneg ha hb) f f2 r hr hF2
    rw [← hua,hs,htval] at hrestart
    calc
      _ = extendPath b hb v r := glueFunction_right a b ha hb u v hmatch t.val hat
      _ = v ⟨r,hr⟩ := congrArg v (projIcc_of_mem hb hr)
      _ = heatFlow period q ν r (u ⟨a,ha,le_rfl⟩)+duhamel period ν b hb f2 r := hsolv _
      _ = _ := hrestart.symm

end EulerDuhamelPasting
end
end EulerChunkUnit

section EulerChunkUnit

/-! Pasting actual high-order viscous mild solutions preserves the derivative-gaining Duhamel formula. -/

noncomputable section

namespace EulerGainedMildPasting

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerVolterraConvolution EulerDuhamelDifferentiation EulerTimePathGluing EulerDuhamelPasting EulerGainedMildFormula
open scoped Topology

/-- Applying an actual bounded spatial map commutes with matching-endpoint time pasting. -/
theorem gluePath_map_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (t : Icc (0 : ℝ) (a+b)) :
    A (gluePath a b ha hb u v hmatch t) =
      gluePath a b ha hb (A.compLeftContinuous ℝ (Icc (0 : ℝ) a) u)
        (A.compLeftContinuous ℝ (Icc (0 : ℝ) b) v) (congrArg A hmatch) t := by
  change A (if t.val ≤ a then extendPath a ha u t.val else extendPath b hb v (t.val-a)) =
    if t.val ≤ a then A (extendPath a ha u t.val) else A (extendPath b hb v (t.val-a))
  split <;> rfl

variable (period : ℝ) [Fact (0 < period)]

/-- Matching actual solutions on adjacent intervals give a genuine gained-derivative mild solution on the union. -/
theorem glue_gained_mild {q : ℕ} (ν : ℝ) (hν : 0 < ν) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, SobolevSpace period (q+1)))
    (v : C(Icc (0 : ℝ) b, SobolevSpace period (q+1)))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩)
    (f : C(Icc (0 : ℝ) (a+b), SobolevSpace period q))
    (f1 : C(Icc (0 : ℝ) a, SobolevSpace period q))
    (f2 : C(Icc (0 : ℝ) b, SobolevSpace period q)) (u₀ : SobolevSpace period (q+1))
    (hF1 : ∀ r ∈ Icc 0 a, extendPath (a+b) (add_nonneg ha hb) f r = extendPath a ha f1 r)
    (hF2 : ∀ r ∈ Icc 0 b, extendPath (a+b) (add_nonneg ha hb) f (a+r) = extendPath b hb f2 r)
    (hsolu : ∀ t : Icc (0 : ℝ) a, u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath a ha f1 (t.val-r)))
    (hsolv : ∀ t : Icc (0 : ℝ) b, v t = heatOperator period (q+1) (2*ν*t.val).toNNReal (u ⟨a,ha,le_rfl⟩)+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath b hb f2 (t.val-r))) :
    ∀ t : Icc (0 : ℝ) (a+b), gluePath a b ha hb u v hmatch t =
      heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath (a+b) (add_nonneg ha hb) f (t.val-r)) := by
  let ul := (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) a) u
  let vl := (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) b) v
  have hml : ul ⟨a,ha,le_rfl⟩ = vl ⟨0,le_rfl,hb⟩ := congrArg (truncateOperator period q) hmatch
  have hul := (gained_mild_iff period q ν hν a ha u₀ f1 u).mp hsolu
  have hvl := (gained_mild_iff period q ν hν b hb (u ⟨a,ha,le_rfl⟩) f2 v).mp hsolv
  have h := glue_ordinary_mild period ν hν.le a b ha hb ul vl hml f f1 f2
    (truncateOperator period q u₀) hF1 hF2 hul hvl
  apply (gained_mild_iff period q ν hν (a+b) (add_nonneg ha hb) u₀ f
    (gluePath a b ha hb u v hmatch)).mpr
  intro t
  exact (gluePath_map_apply (truncateOperator period q) a b ha hb u v hmatch t).trans (h t)

end EulerGainedMildPasting
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual nonlinear source paths commute with restriction and adjacent-interval solution pasting. -/

noncomputable section

namespace EulerWindowSource

open MeasureTheory Set EulerVolterraConvolution EulerUniformHeatLocal EulerQuadraticSource
  EulerTimePathGluing EulerGainedMildPasting
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The actual nonlinear forcing evaluated along a solution on a translated compact time window. -/
def windowSource {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a T : ℝ) (ha : 0 ≤ a) (haT : a+T ≤ S) (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, Y) :=
  ⟨fun t => C.apply (timeWindow a T ha haT t) (u t),
    C.continuous.comp ((timeWindow a T ha haT).continuous.prodMk u.continuous)⟩

/-- The clamped source has its literal nonlinear value at every time inside its actual window. -/
theorem windowSource_extend {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a T : ℝ) (ha : 0 ≤ a) (hT : 0 ≤ T) (haT : a+T ≤ S)
    (u : C(Icc (0 : ℝ) T, X)) (r : ℝ) (hr : r ∈ Icc 0 T) :
    extendPath T hT (windowSource C a T ha haT u) r =
      C.apply (timeWindow a T ha haT ⟨r,hr⟩) (extendPath T hT u r) :=
  congrArg (fun t => C.apply (timeWindow a T ha haT t) (extendPath T hT u r)) (projIcc_of_mem hT hr)

/-- At zero offset the actual source path is exactly the initial-interval source used by the local solver. -/
theorem windowSource_zero {S T : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (hT : 0 ≤ T) (hTS : T ≤ S) (u : C(Icc (0 : ℝ) T, X)) (r : ℝ) :
    extendPath T hT (windowSource C 0 T le_rfl (by simpa using hTS) u) r =
      C.apply (timeInclusion hTS (projIcc 0 T hT r)) (extendPath T hT u r) := by
  apply congrArg (fun t => C.apply t (extendPath T hT u r))
  apply Subtype.ext
  exact zero_add _

/-- Before the restart, the literal nonlinear source of the pasted solution is the old source. -/
theorem windowSource_glue_left {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (habS : a+b ≤ S)
    (u : C(Icc (0 : ℝ) a, X)) (v : C(Icc (0 : ℝ) b, X))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (r : ℝ) (hr : r ∈ Icc 0 a) :
    extendPath (a+b) (add_nonneg ha hb)
      (windowSource C 0 (a+b) le_rfl (by simpa using habS) (gluePath a b ha hb u v hmatch)) r =
      extendPath a ha (windowSource C 0 a le_rfl (by linarith) u) r := by
  have hru : r ∈ Icc 0 (a+b) := ⟨hr.1,by linarith [hr.2]⟩
  have h1 := windowSource_extend C 0 (a+b) le_rfl (add_nonneg ha hb) (by simpa using habS)
    (gluePath a b ha hb u v hmatch) r hru
  have h2 := windowSource_extend C 0 a le_rfl ha (by linarith) u r hr
  have ht : timeWindow 0 (a+b) le_rfl (by simpa using habS) ⟨r,hru⟩ =
      timeWindow 0 a le_rfl (by linarith) ⟨r,hr⟩ := by apply Subtype.ext; rfl
  exact h1.trans ((congrArg₂ C.apply ht (gluePath_left a b ha hb u v hmatch r hr)).trans h2.symm)

/-- After the restart, the literal nonlinear source of the pasted solution is the translated new source. -/
theorem windowSource_glue_right {S : ℝ} (C : Coefficients (Icc (0 : ℝ) S) X Y)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (habS : a+b ≤ S)
    (u : C(Icc (0 : ℝ) a, X)) (v : C(Icc (0 : ℝ) b, X))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (r : ℝ) (hr : r ∈ Icc 0 b) :
    extendPath (a+b) (add_nonneg ha hb)
      (windowSource C 0 (a+b) le_rfl (by simpa using habS) (gluePath a b ha hb u v hmatch)) (a+r) =
      extendPath b hb (windowSource C a b ha habS v) r := by
  have hru : a+r ∈ Icc 0 (a+b) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h1 := windowSource_extend C 0 (a+b) le_rfl (add_nonneg ha hb) (by simpa using habS)
    (gluePath a b ha hb u v hmatch) (a+r) hru
  have h2 := windowSource_extend C a b ha hb habS v r hr
  have ht : timeWindow 0 (a+b) le_rfl (by simpa using habS) ⟨a+r,hru⟩ =
      timeWindow a b ha habS ⟨r,hr⟩ := by apply Subtype.ext; exact zero_add _
  exact h1.trans ((congrArg₂ C.apply ht (gluePath_right a b ha hb u v hmatch r hr)).trans h2.symm)

end EulerWindowSource
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact continuation-by-pasting for the actual projected quadratic viscous equation. -/

noncomputable section

namespace EulerQuadraticMildPasting

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerVolterraConvolution
  EulerUniformHeatLocal EulerQuadraticSource EulerTimePathGluing EulerGainedMildPasting EulerWindowSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The local solver's actual quadratic Duhamel formula is exactly the literal zero-offset nonlinear source formula. -/
theorem quadratic_mild_window_iff {q : ℕ} (ν : ℝ) (hν : 0 < ν) {S T : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (u₀ : SobolevSpace period (q+1)) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    (∀ t, u t = quadraticDuhamel period ν hν hT hTS C u₀ u t) ↔
    (∀ t : Icc (0 : ℝ) T, u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
        (extendPath T hT (windowSource C 0 T le_rfl (by simpa using hTS) u) (t.val-r))) := by
  have he (t : Icc (0 : ℝ) T) : quadraticDuhamel period ν hν hT hTS C u₀ u t =
      heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (windowSource C 0 T le_rfl (by simpa using hTS) u) (t.val-r)) := by
    unfold quadraticDuhamel
    apply congrArg (fun x => heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+x)
    apply intervalIntegral.integral_congr
    intro r _
    exact congrArg (heatKernel period q ν hν r) (windowSource_zero C hT hTS u (t.val-r)).symm
  constructor
  · intro h t
    exact (h t).trans (he t)
  · intro h t
    exact (h t).trans (he t).symm

/-- The actual projected quadratic mild equation is preserved when a genuine local restart is appended. -/
theorem glue_quadratic_mild {q : ℕ} (ν : ℝ) (hν : 0 < ν) {S : ℝ}
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (haS : a ≤ S) (habS : a+b ≤ S)
    (u : C(Icc (0 : ℝ) a, SobolevSpace period (q+1)))
    (v : C(Icc (0 : ℝ) b, SobolevSpace period (q+1)))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) (u₀ : SobolevSpace period (q+1))
    (hsolu : ∀ t, u t = quadraticDuhamel period ν hν ha haS C u₀ u t)
    (hsolv : ∀ t : Icc (0 : ℝ) b, v t = heatOperator period (q+1) (2*ν*t.val).toNNReal (u ⟨a,ha,le_rfl⟩)+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
        (C.apply (timeWindow a b ha habS (projIcc 0 b hb (t.val-r))) (v (projIcc 0 b hb (t.val-r))))) :
    ∀ t, gluePath a b ha hb u v hmatch t = quadraticDuhamel period ν hν (add_nonneg ha hb) habS C u₀
      (gluePath a b ha hb u v hmatch) t := by
  apply (quadratic_mild_window_iff period ν hν (add_nonneg ha hb) habS C u₀
    (gluePath a b ha hb u v hmatch)).mpr
  exact glue_gained_mild period ν hν a b ha hb u v hmatch
    (windowSource C 0 (a+b) le_rfl (by simpa using habS) (gluePath a b ha hb u v hmatch))
    (windowSource C 0 a le_rfl (by simpa using haS) u) (windowSource C a b ha habS v) u₀
    (windowSource_glue_left C a b ha hb habS u v hmatch)
    (windowSource_glue_right C a b ha hb habS u v hmatch)
    ((quadratic_mild_window_iff period ν hν ha haS C u₀ u).mp hsolu) hsolv

end EulerQuadraticMildPasting
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine finite-time continuation of actual viscous mild solutions from an a priori Sobolev bound. -/

noncomputable section

namespace EulerBoundedMildContinuation

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerVolterraConvolution
  EulerUniformHeatLocal EulerQuadraticSource EulerTimePathGluing EulerQuadraticMildPasting
open scoped Topology

/-- The next actual time window ends at the smaller of one full step and the terminal time. -/
theorem advance_time_eq (a δ S : ℝ) : a+min δ (S-a) = min (a+δ) S := by
  by_cases h : δ ≤ S-a
  · rw [min_eq_left h, min_eq_left (by linarith : a+δ ≤ S)]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith : S ≤ a+δ)]
    ring

/-- Repeated genuine local windows reach each successive point of a fixed finite time grid. -/
theorem advance_grid (S δ a : ℝ) (hδ : 0 ≤ δ) (n : ℕ)
    (hgrid : min ((n : ℝ)*δ) S ≤ a) :
    min (((n+1 : ℕ) : ℝ)*δ) S ≤ a+min δ (S-a) := by
  rw [advance_time_eq]
  apply le_min
  · by_cases hn : (n : ℝ)*δ ≤ S
    · have hna : (n : ℝ)*δ ≤ a := by simpa only [min_eq_left hn] using hgrid
      apply (min_le_left _ _).trans
      push_cast
      nlinarith only [hna]
    · have hSa : S ≤ a := by simpa only [min_eq_right (le_of_not_ge hn)] using hgrid
      exact (min_le_right _ _).trans (by linarith)
  · exact min_le_right _ _

variable (period : ℝ) [Fact (0 < period)]

/-- An actual uniform Sobolev bound on partial solutions yields a genuine solution on the whole prescribed interval.
The continuation is constructed by finitely many actual local heat solves and exact nonlinear pasting. -/
theorem exists_global_mild_of_bound (q : ℕ) (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 < S)
    (R : ℝ) (hR : 0 ≤ R) (u₀ : SobolevSpace period (q+1)) (hu₀ : ‖u₀‖ ≤ R)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))),
      (∀ t, u t = quadraticDuhamel period ν hν hT hTS C u₀ u t) → ‖u‖ ≤ R) :
    ∃ u : C(Icc (0 : ℝ) S, SobolevSpace period (q+1)),
      ‖u‖ ≤ R ∧ u ⟨0,le_rfl,hS.le⟩ = u₀ ∧
        ∀ t, u t = quadraticDuhamel period ν hν hS.le le_rfl C u₀ u t := by
  obtain ⟨δ,hδ,_,hlocal⟩ := exists_uniform_restart_time period q ν hν S hS R hR C
  have hind : ∀ n : ℕ, ∃ (a : ℝ) (ha : 0 ≤ a) (haS : a ≤ S),
      min ((n : ℝ)*δ) S ≤ a ∧
      ∃ u : C(Icc (0 : ℝ) a, SobolevSpace period (q+1)),
        ∀ t, u t = quadraticDuhamel period ν hν ha haS C u₀ u t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨u,_,_,hsol⟩ := hlocal 0 0 le_rfl le_rfl (by linarith) hδ.le u₀ hu₀
      refine ⟨0,le_rfl,hS.le,?_,u,?_⟩
      · simpa only [Nat.cast_zero,zero_mul] using min_le_left (0 : ℝ) S
      · apply (quadratic_mild_window_iff period ν hν le_rfl hS.le C u₀ u).mpr
        exact hsol
    | succ n ih =>
      obtain ⟨a,ha,haS,hgrid,u,hsolu⟩ := ih
      let b := min δ (S-a)
      have hb : 0 ≤ b := le_min hδ.le (sub_nonneg.mpr haS)
      have hbδ : b ≤ δ := min_le_left _ _
      have habS : a+b ≤ S := by have h := min_le_right δ (S-a); dsimp [b]; linarith
      have hu : ‖u ⟨a,ha,le_rfl⟩‖ ≤ R :=
        (u.norm_coe_le_norm _).trans (hbound a ha haS u hsolu)
      obtain ⟨v,_,hv0,hsolv⟩ := hlocal a b ha hb habS hbδ (u ⟨a,ha,le_rfl⟩) hu
      let w := gluePath a b ha hb u v hv0.symm
      have hw := glue_quadratic_mild period ν hν C a b ha hb haS habS u v hv0.symm u₀ hsolu hsolv
      exact ⟨a+b,add_nonneg ha hb,habS,advance_grid S δ a hδ.le n hgrid,w,hw⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (S/δ)
  have hN : S ≤ (n : ℝ)*δ := (div_le_iff₀ hδ).mp hn
  obtain ⟨a,ha,haS,hgrid,u,hsol⟩ := hind n
  have hSa : S ≤ a := by simpa only [min_eq_right hN] using hgrid
  have he : a = S := le_antisymm haS hSa
  subst a
  refine ⟨u,hbound S ha haS u hsol,?_,hsol⟩
  have hz := hsol ⟨0,le_rfl,hS.le⟩
  simpa only [quadraticDuhamel,mul_zero,Real.toNNReal_zero,heatOperator_zero,intervalIntegral.integral_same,add_zero] using hz

end EulerBoundedMildContinuation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual divergence-free continuation of the concrete viscous correction equation. -/

noncomputable section

namespace EulerCorrectionContinuation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerQuadraticSource EulerDivergenceFreeHeat EulerBoundedMildContinuation
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every actual partial zero-initial correction solution preserves the lifted divergence constraint. -/
theorem correction_mild_divergenceFree {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν)
    {T S : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S)
    (D : CorrectionData period q (Icc (0 : ℝ) S))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t, e t = quadraticDuhamel period ν hν hT hTS (D.coefficients period hq) 0 e t) :
    ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction := by
  let F := ((D.coefficients period hq).comp (timeInclusion hTS)).apply
  have hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q+1) => F p.1 p.2) :=
    ((D.coefficients period hq).comp (timeInclusion hTS)).continuous
  have hz := mild_solution_preserves_gradient_zero period D.κ D.direction ν hν T hT 0
    (map_zero _) F hF (fun t u => D.source_gradient_zero period hq (timeInclusion hTS t) u) e hsol
  intro t
  exact (gradientEvaluation_zero_iff period D.κ D.direction (e t)).mp (hz t)

/-- A genuine a-priori Sobolev bound continues the actual zero-initial viscous Euler correction across the prescribed interval. -/
theorem exists_global_correction_of_bound {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (S : ℝ) (hS : 0 < S) (R : ℝ) (hR : 0 ≤ R)
    (D : CorrectionData period q (Icc (0 : ℝ) S))
    (hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))),
      (∀ t, e t = quadraticDuhamel period ν hν hT hTS (D.coefficients period hq) 0 e t) → ‖e‖ ≤ R) :
    ∃ e : C(Icc (0 : ℝ) S, SobolevSpace period (q+1)),
      ‖e‖ ≤ R ∧ e ⟨0,le_rfl,hS.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      ∀ t, e t = quadraticDuhamel period ν hν hS.le le_rfl (D.coefficients period hq) 0 e t := by
  obtain ⟨e,he,hi,hsol⟩ := exists_global_mild_of_bound period q ν hν S hS R hR 0
    (by simpa only [norm_zero] using hR) (D.coefficients period hq) hbound
  exact ⟨e,he,hi,correction_mild_divergenceFree period hq ν hν hS.le le_rfl D e hsol,hsol⟩

end EulerCorrectionContinuation
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear Gevrey bootstrap applies uniformly to every partial correction solution. -/

noncomputable section

namespace EulerPartialCorrectionBootstrap

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerCorrectionEnergyBootstrap
  EulerCorrectionBudgetRestriction EulerCorrectionContinuation EulerGevreyMetricEstimate
  EulerQuadraticSource EulerVolterraConvolution EulerSobolevHeat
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
    (B : SpatialBudget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period S hS D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.B0+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.Rc ≤ 1)
    (hsmall : 2*B.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.B0+Δ)*t.val)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hsol : ∀ t, e t = quadraticDuhamel period ν hν hT hTS
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) :
    ∀ t : Icc (0 : ℝ) T,
      energyNorm period N hN (R (timeInclusion hTS t)) (K.operatorPath period (timeInclusion hTS t)) (e t)
        ≤ 2*B.residual*Real.exp (3*C*t.val) ∧
      energyNorm period N hN (R (timeInclusion hTS t)) (K.operatorPath period (timeInclusion hTS t)) (e t) ≤ Δ/2 := by
  let f := timeInclusion hTS
  let Dt := D.comp period f
  let Bt := EulerCorrectionBudgetRestriction.SpatialBudget.restrict period B hTS
  let Kt := EulerCorrectionBudgetRestriction.MetricBudget.restrict period K hT hTS
  let Rt := R.comp f
  let Rd : C(Icc (0 : ℝ) T,ℝ) := ContinuousMap.const _ (-2*C*(B.B0+Δ))
  have hCp : 0 < C := (combinedConstant_pos period B K).trans_le hC
  have hB0 := B.B0_nonneg
  have hr := B.residual_pos
  have hdecayT : 2*C*(B.B0+Δ)*T ≤ ρ0/2 :=
    (mul_le_mul_of_nonneg_left hTS (by positivity : 0 ≤ 2*C*(B.B0+Δ))).trans hdecay
  have hsmallT : 2*B.residual*Real.exp (3*C*T) ≤ Δ/2 := by
    apply le_trans _ hsmall
    gcongr
  have he := correction_mild_divergenceFree period hq ν hν hT hTS
    (lowerData period D KG KL KQ hGq hLq hQq) e hsol
  have ht := correction_mild_bootstrap period hq T hT Dt
    (fun t => KG (f t)) (fun t => KL (f t)) (fun i t => KQ i (f t))
    (hGq.comp f.continuous) (hLq.comp f.continuous) (fun i => (hQq i).comp f.continuous)
    (hG.comp f.continuous) N hN Rt Rd Bt Kt C Δ ρ0 hC hΔ hΔ1 hρ0
    hdecayT hscale hsmallT (fun t => hR (f t)) (fun _ => rfl) ν hν hν1 e
    (fun t => hsol t) (fun t => hz (f t)) he
  exact ht

end EulerPartialCorrectionBootstrap
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual complete-Sobolev control from a positive-radius finite Gevrey bound, for parabolic continuation. -/

noncomputable section

namespace EulerGevreyContinuationNorm

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerJetProductBounds EulerH6Pressure EulerSobolevGevreyOperators EulerPacketWeights EulerGevreyMetricEstimate

/-- At every retained derivative order, the Gevrey weight is bounded below by one positive fixed-cutoff weight. -/
theorem weight_lower (ρ δ : ℝ) (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ1 : δ ≤ 1)
    (n N : ℕ) (hn : n ≤ N) : weight δ N ≤ weight ρ n := by
  have hρ : 0 ≤ ρ := hδ.le.trans hδρ
  have hp : δ^N ≤ ρ^n := (pow_le_pow_of_le_one hδ.le hδ1 hn).trans (pow_le_pow_left₀ hδ.le hδρ n)
  have hf : (n.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hn
  have hsq : (n.factorial : ℝ)^2 ≤ (N.factorial : ℝ)^2 := by
    nlinarith [show (0 : ℝ) ≤ (n.factorial : ℝ) from Nat.cast_nonneg _]
  exact div_le_div₀ (pow_nonneg hρ n) hp (by positivity) hsq

variable (period : ℝ) [Fact (0 < period)]

/-- Each actual derivative coordinate is bounded by its genuine homogeneous derivative-sum norm. -/
theorem word_le_level {s : ℕ} (u : SobolevSpace period s) (w : SobolevWord s) :
    ‖u.val w‖ ≤ levelNorm period (toJet period u) w.1.val := by
  rw [levelNorm_eq_words]
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin w.1.val → Fin 4)))
    (fun v _ => norm_nonneg ((toJet period u).word v)) (Finset.mem_univ w.2)
  rw [toJet_word period u (by have := w.1.isLt; omega) w.2] at h
  exact h

/-- Every derivative coordinate through the full energy order is contained in one retained external/base block. -/
theorem level_le_block {s : ℕ} (u : SobolevSpace period s) (N m : ℕ) (hm : m ≤ N+6) :
    levelNorm period (toJet period u) m ≤ blockNorm period (toJet period u) 6 (min m N) := by
  let n := min m N
  have hn : n ≤ m := Nat.min_le_left m N
  have hr : m-n ≤ 6 := by dsimp [n]; omega
  have he : n+(m-n) = m := Nat.add_sub_of_le hn
  have h := Finset.single_le_sum (s := Finset.range 7)
    (fun r _ => (levelNorm_nonneg (toJet period u) : 0 ≤ levelNorm period (toJet period u) (n+r)))
    (show m-n ∈ Finset.range 7 by exact Finset.mem_range.mpr (by omega))
  rw [he] at h
  exact h

/-- A finite actual Gevrey bound controls the complete energy-order Sobolev norm on every positive-radius interval. -/
theorem norm_le_weighted {s : ℕ} (N : ℕ) (hS : s ≤ N+6) (ρ δ : ℝ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ1 : δ ≤ 1) (u : SobolevSpace period s) :
    ‖u‖ ≤ weightedNorm period 6 N ρ u / weight δ N := by
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have hw : 0 < weight δ N := weight_pos hδ N
  change ‖u.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (weightedNorm_nonneg period 6 N ρ hρ u) hw.le)).mpr
  intro w
  have hm : w.1.val ≤ N+6 := (Nat.le_of_lt_succ w.1.isLt).trans hS
  let n := min w.1.val N
  have hn : n ≤ N := Nat.min_le_right w.1.val N
  have hc := (word_le_level period u w).trans (level_le_block period u N w.1.val hm)
  have hh := Finset.single_le_sum (s := Finset.range (N+1))
    (fun i _ => mul_nonneg (weight_pos hρ i).le (show 0 ≤ blockNorm period (toJet period u) 6 i from blockNorm_nonneg _))
    (show n ∈ Finset.range (N+1) by exact Finset.mem_range.mpr (by omega))
  have hle : weight δ N*‖u.val w‖ ≤ weightedNorm period 6 N ρ u := by
    calc
      _ ≤ weight ρ n*‖u.val w‖ := mul_le_mul_of_nonneg_right (weight_lower ρ δ hδ hδρ hδ1 n N hn) (norm_nonneg _)
      _ ≤ weight ρ n*blockNorm period (toJet period u) 6 n := mul_le_mul_of_nonneg_left hc (weight_pos hρ n).le
      _ ≤ _ := hh
  exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using hle)

/-- A metric Gevrey bound gives the actual finite-Sobolev state bound needed by the uniform local restart theorem. -/
theorem norm_le_metric {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (hS : s ≤ N+6) (ρ δ : ℝ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ1 : δ ≤ 1)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ inner ℝ (K v) v) :
    ‖u‖ ≤ metricAmplification c*energyNorm period N hN ρ K u / weight δ N := by
  exact (norm_le_weighted period N hS ρ δ hδ hδρ hδ1 u).trans
    (div_le_div_of_nonneg_right (weightedNorm_le_energy period N hN ρ (hδ.trans_le hδρ) K u c hc hK) (weight_pos hδ N).le)

end EulerGevreyContinuationNorm
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine metric Gevrey bound supplies the uniform Banach norm used in actual continuation. -/

noncomputable section

namespace EulerGevreyPathNorm

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGevreyMetricEstimate
  EulerGevreyContinuationNorm EulerEnergyMetricPaths EulerPacketWeights
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A uniform metric-energy bound controls the actual continuous Sobolev path norm. -/
theorem norm_le_of_energy_bound {q : ℕ} (N : ℕ) (hN : N+6 ≤ q+1) (hS : q+1 ≤ N+6)
    (T : ℝ) (R : C(Icc (0 : ℝ) T,ℝ))
    (K : C(Icc (0 : ℝ) T,LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (c δ E : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : 0 ≤ E)
    (hR : ∀ t, δ ≤ R t) (hK : ∀ t v, c^2*‖v‖^2 ≤ inner ℝ (K t v) v)
    (he : ∀ t, energyPath period N hN T R K e t ≤ E) :
    ‖e‖ ≤ metricAmplification c*E/weight δ N := by
  have ha : 0 ≤ metricAmplification c := (by norm_num : (0 : ℝ) ≤ 1).trans (metricAmplification_one_le hc)
  have hw := weight_pos hδ N
  apply (ContinuousMap.norm_le e (div_nonneg (mul_nonneg ha hE) hw.le)).mpr
  intro t
  have h := norm_le_metric period N hN hS (R t) δ hδ (hR t) hδ1 (K t) (e t) c hc (hK t)
  have he' : energyNorm period N hN (R t) (K t) (e t) ≤ E := by
    simpa only [energyPath_apply] using he t
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' ha) hw.le)

end EulerGevreyPathNorm
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every actual continued mild correction obeys the literal viscous PDE with its genuine coercive pressure. -/

noncomputable section

namespace EulerCorrectionContinuation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerQuadraticSource EulerMildEquationBridge EulerSobolevHeatGenerator EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The literal PDE follows at every interior time from any actual correction mild solution. -/
theorem correction_mild_hasDerivAt {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν)
    {T S : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S)
    (D : CorrectionData period q (Icc (0 : ℝ) S))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hsol : ∀ t, e t = quadraticDuhamel period ν hν hT hTS (D.coefficients period hq) 0 e t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT e r))
      (ν • laplacianEvaluation period (q+1) (by omega) (e ⟨t,ht.1.le,ht.2.le⟩) -
        value period (D.rawSource period hq (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩) (e ⟨t,ht.1.le,ht.2.le⟩)) -
        (D.metric.coefficient (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩)).operator
          (value period (D.pressure period hq (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩) (e ⟨t,ht.1.le,ht.2.le⟩)))) t := by
  let F := ((D.coefficients period hq).comp (timeInclusion hTS)).apply
  have hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q+1) => F p.1 p.2) :=
    ((D.coefficients period hq).comp (timeInclusion hTS)).continuous
  have hp := viscous_mild_hasDerivAt period (by omega : 2 ≤ q) ν hν T hT 0 F hF e hsol t ht
  change HasDerivAt _ (ν • laplacianEvaluation period (q+1) _ (e ⟨t,ht.1.le,ht.2.le⟩) +
    value period ((D.coefficients period hq).apply (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩) (e ⟨t,ht.1.le,ht.2.le⟩))) t at hp
  rw [D.source_value period hq] at hp
  convert hp using 1
  abel

end EulerCorrectionContinuation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual global-in-time viscous correction from concrete Gevrey coefficient and residual budgets. -/

noncomputable section

namespace EulerGlobalGevreyCorrection

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerPartialCorrectionBootstrap
  EulerCorrectionContinuation EulerGevreyMetricEstimate EulerGevreyPathNorm EulerEnergyMetricPaths
  EulerQuadraticSource EulerPacketWeights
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
    (B : SpatialBudget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.B0+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.Rc ≤ 1)
    (hsmall : 2*B.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.B0+Δ)*t.val)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      e ⟨0,le_rfl,hS.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      (∀ t, e t = quadraticDuhamel period ν hν hS.le le_rfl
        ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 e t) ∧
      (∀ t, energyNorm period N hN (R t) (K.operatorPath period t) (e t)
          ≤ 2*B.residual*Real.exp (3*C*t.val) ∧
        energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ Δ/2) ∧
      ‖e‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N := by
  let δ := min (ρ0/2) 1
  let M := metricAmplification K.c*(Δ/2)/weight δ N
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have ha : 0 ≤ metricAmplification K.c :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (metricAmplification_one_le K.c_pos)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg ha (by positivity)) (weight_pos hδ N).le
  have hCp : 0 < C := (combinedConstant_pos period B K).trans_le hC
  have hcoef : 0 ≤ 2*C*(B.B0+Δ) := by have := B.B0_nonneg; positivity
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
    have hb := partial_correction_bootstrap period hq S hS.le D KG KL KQ hGq hLq hQq hG
      N hN R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR ν hν hν1 hz T hT hTS e hsol
    apply norm_le_of_energy_bound period N hN hNfull T (R.comp (timeInclusion hTS))
      ((K.operatorPath period).comp (timeInclusion hTS)) e K.c δ (Δ/2) K.c_pos hδ hδ1 (by positivity)
      (fun t => hrad (timeInclusion hTS t)) (fun t => K.operator_coercive period (timeInclusion hTS t))
    intro t
    rw [energyPath_apply]
    exact (hb t).2
  obtain ⟨e,he,hi,hd,hsol⟩ := exists_global_correction_of_bound period hq ν hν S hS M hM
    (lowerData period D KG KL KQ hGq hLq hQq) hbound
  have hb := partial_correction_bootstrap period hq S hS.le D KG KL KQ hGq hLq hQq hG
    N hN R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR ν hν hν1 hz S hS.le le_rfl e hsol
  exact ⟨e,hi,hd,hsol,hb,he⟩

end EulerGlobalGevreyCorrection
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual viscous term vanishes uniformly for a uniformly Sobolev-bounded approximation family. -/

noncomputable section

namespace EulerViscosityDefect

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeatGenerator
open scoped Topology

/-- A concrete strictly positive sequence of viscosities tending to zero. -/
def viscositySequence (n : ℕ) : ℝ := 1/((n : ℝ)+1)

/-- Each concrete approximation viscosity is strictly positive. -/
theorem viscositySequence_pos (n : ℕ) : 0 < viscositySequence n := by
  unfold viscositySequence
  positivity

/-- Each concrete approximation viscosity lies in the fixed unit interval. -/
theorem viscositySequence_le_one (n : ℕ) : viscositySequence n ≤ 1 := by
  unfold viscositySequence
  apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ)+1)).mpr
  have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The actual chosen viscosity sequence converges to zero. -/
theorem viscositySequence_tendsto : Filter.Tendsto viscositySequence Filter.atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable (period : ℝ) [Fact (0 < period)]

/-- The literal viscosity times the spatial Laplacian, as a continuous L² time path. -/
def viscousDefect {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ)
    (e : C(Icc (0 : ℝ) T,SobolevSpace period q)) : C(Icc (0 : ℝ) T,LiftL2 period) :=
  ν • (laplacianEvaluation period q hq).compLeftContinuous ℝ (Icc (0 : ℝ) T) e

/-- The actual viscous PDE term is uniformly bounded by the complete Sobolev path norm. -/
theorem viscousDefect_bound {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ)
    (e : C(Icc (0 : ℝ) T,SobolevSpace period q)) :
    ‖viscousDefect period hq ν T e‖ ≤ 4 * |ν| * ‖e‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 4 * |ν| * ‖e‖)).mpr
  intro t
  change ‖ν • laplacianEvaluation period q hq (e t)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |ν| * (4*‖e t‖) := mul_le_mul_of_nonneg_left (laplacianEvaluation_bound period hq (e t)) (abs_nonneg ν)
    _ ≤ |ν| * (4*‖e‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e.norm_coe_le_norm t) (by norm_num)) (abs_nonneg ν)
    _ = _ := by ring

/-- Every uniformly bounded genuine Sobolev approximation family has a uniformly vanishing viscous PDE defect. -/
theorem viscousDefect_tendsto_zero {q : ℕ} (hq : 2 ≤ q) (T M : ℝ)
    (e : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q)) (he : ∀ n, ‖e n‖ ≤ M) :
    Filter.Tendsto (fun n => viscousDefect period hq (viscositySequence n) T (e n)) Filter.atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (show Filter.Tendsto (fun n => 4*viscositySequence n*M) Filter.atTop (𝓝 0) from by
      simpa only [mul_zero,zero_mul] using (viscositySequence_tendsto.const_mul 4).mul_const M)
  have h := viscousDefect_bound period hq (viscositySequence n) T (e n)
  rw [abs_of_pos (viscositySequence_pos n)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (he n)
    (mul_nonneg (by norm_num) (viscositySequence_pos n).le))

end EulerViscosityDefect
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine uniformly bounded viscous approximation family with a uniformly vanishing PDE viscosity term. -/

noncomputable section

namespace EulerViscousCorrectionFamily

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerGlobalGevreyCorrection EulerViscosityDefect
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual finite-cutoff correction has a viscosity approximation sequence with uniform energy control and a uniformly vanishing literal viscous term.
This theorem does not assert convergence of the nonlinear solution sequence itself. -/
theorem exists_viscous_correction_family {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (hNfull : q+1 ≤ N+6) (R : C(Icc (0 : ℝ) S,ℝ))
    (B : SpatialBudget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.B0+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.Rc ≤ 1)
    (hsmall : 2*B.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.B0+Δ)*t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : ℕ → C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      (∀ n, (e n) ⟨0,le_rfl,hS.le⟩ = 0 ∧
        (∀ t, value period (e n t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        (∀ t, e n t = quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
          ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (e n) t) ∧
        (∀ t, energyNorm period N hN (R t) (K.operatorPath period t) (e n t)
            ≤ 2*B.residual*Real.exp (3*C*t.val) ∧
          energyNorm period N hN (R t) (K.operatorPath period t) (e n t) ≤ Δ/2) ∧
        ‖e n‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N) ∧
      Filter.Tendsto (fun n => viscousDefect period (by omega : 2 ≤ q+1) (viscositySequence n) S (e n))
        Filter.atTop (𝓝 0) := by
  have h := fun n => exists_global_gevrey_correction period hq S hS D KG KL KQ hGq hLq hQq hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR
    (viscositySequence n) (viscositySequence_pos n) (viscositySequence_le_one n) hz
  choose e hi hd hm he hb using h
  refine ⟨e,fun n => ⟨hi n,hd n,hm n,he n,hb n⟩,?_⟩
  exact viscousDefect_tendsto_zero period (by omega : 2 ≤ q+1) S
    (metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N) e hb

end EulerViscousCorrectionFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact identification of the nonlinear Sobolev transport with the operator used in metric energy. -/

noncomputable section

namespace EulerSobolevMetricTransport

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevTransport

variable (period : ℝ) [Fact (0 < period)]

/-- The derivative-losing nonlinear transport has exactly the H¹ transport used in the proved metric pairing bound. -/
theorem transportBilinear_eq_transportOperator {q : ℕ} (hq : 6 ≤ q)
    (κ : ℝ) (m : Vector3) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) :
    value period (transportBilinear period hq (velocityComponents κ m) (velocityComponents_norm κ m hκ hm) u v) =
      transportOperator period (by omega : 3 ≤ q) κ m (truncateOperator period q u)
        (restrictOperator period (by omega : 1 ≤ q+1) v) := by
  rw [transportBilinear_value, transportOperator_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

end EulerSobolevMetricTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual L² bounds for the lower-order difference terms in nonlinear transport. -/

noncomputable section

namespace EulerSobolevL2Stability

open MeasureTheory EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSobolevL2Product EulerSobolevTransport EulerCorrectionOperators
  EulerSobolevCoefficientPressure EulerVectorCylinder
open scoped Topology ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The actual scalar-vector product is L² bounded in its first input when the second input has three Sobolev derivatives. -/
theorem scalarProduct_reverse_norm {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u v : SobolevSpace period q) :
    ‖scalarProduct period hq L u (value period v)‖ ≤
      (‖L‖*sobolevEmbeddingConstant period q)*‖v‖*‖value period u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarProduct_ae period hq L u (value period v),value_ae_bound period hq v] with x hp hv
  rw [hp,norm_smul]
  calc
    _ ≤ (‖L‖*‖value period u x‖)*(sobolevEmbeddingConstant period q*‖v‖) :=
      mul_le_mul (L.le_opNorm _) hv (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- Actual nonlinear transport is L² bounded in its advecting input by one higher Sobolev norm of the advected input. -/
theorem transport_reverse_norm {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) :
    ‖value period (transportBilinear period hq L hL u v)‖ ≤
      (4*sobolevEmbeddingConstant period q)*‖v‖*‖value period u‖ := by
  rw [transportBilinear_value]
  have hi (i : Fin 4) : ‖scalarProduct period (by omega : 3 ≤ q) (L i)
      (truncateOperator period q u) (value period (derivativeOperator period q i v))‖ ≤
      sobolevEmbeddingConstant period q*‖v‖*‖value period u‖ := by
    have h := scalarProduct_reverse_norm period (by omega : 3 ≤ q) (L i)
      (truncateOperator period q u) (derivativeOperator period q i v)
    rw [value_truncateOperator] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hL i)
        (sobolevEmbeddingConstant_nonneg period q))) (derivativeOperator_bound period i v)
      (norm_nonneg _) (sobolevEmbeddingConstant_nonneg period q)
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hi i))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using h

/-- A genuine coefficient-weighted coordinate product is L² bounded in the vector factor. -/
theorem coordinate_coefficient_norm {q : ℕ} (hq : 6 ≤ q) (C : SmoothCoefficient period)
    (K : CoefficientJet period standardDirection q C) (i : Fin 3)
    (u v : SobolevSpace period (q+1)) :
    ‖value period (coefficientSobolevOperator period K (coordinateProduct period hq i u v))‖ ≤
      (C.bound*sobolevEmbeddingConstant period q)*‖u‖*‖value period v‖ := by
  rw [coefficientSobolevOperator_value]
  have hp : value period (coordinateProduct period hq i u v) =
      scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
        (truncateOperator period q u) (value period (truncateOperator period q v)) :=
    productHq_value period hq (coordinate 3 i) (coordinate_norm_le 3 i) _ _
  rw [hp,value_truncateOperator]
  have hC := C.operator.le_opNorm (scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (value period v))
  have hCn : ‖C.operator‖ ≤ C.bound := EulerLiftedPressure.coefficientOperator_norm_le
    C.coefficient C.measurable C.bound C.norm_bound
  have hs := scalarProduct_norm period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (value period v)
  have hs' : ‖scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
      (truncateOperator period q u) (value period v)‖ ≤ sobolevEmbeddingConstant period q*‖u‖*‖value period v‖ := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (coordinate_norm_le 3 i)
        (sobolevEmbeddingConstant_nonneg period q))) (truncateOperator_bound period u)
      (norm_nonneg _) (sobolevEmbeddingConstant_nonneg period q)
  exact hC.trans ((mul_le_mul hCn hs' (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- A genuine coefficient-weighted coordinate product is also L² bounded in its scalar factor. -/
theorem coordinate_coefficient_reverse_norm {q : ℕ} (hq : 6 ≤ q) (C : SmoothCoefficient period)
    (K : CoefficientJet period standardDirection q C) (i : Fin 3)
    (u v : SobolevSpace period (q+1)) :
    ‖value period (coefficientSobolevOperator period K (coordinateProduct period hq i u v))‖ ≤
      (C.bound*sobolevEmbeddingConstant period q)*‖v‖*‖value period u‖ := by
  rw [coefficientSobolevOperator_value]
  have hp : value period (coordinateProduct period hq i u v) =
      scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
        (truncateOperator period q u) (value period (truncateOperator period q v)) :=
    productHq_value period hq (coordinate 3 i) (coordinate_norm_le 3 i) _ _
  rw [hp]
  have hC := C.operator.le_opNorm (scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (value period (truncateOperator period q v)))
  have hCn : ‖C.operator‖ ≤ C.bound := EulerLiftedPressure.coefficientOperator_norm_le
    C.coefficient C.measurable C.bound C.norm_bound
  have hs := scalarProduct_reverse_norm period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (truncateOperator period q v)
  simp only [value_truncateOperator] at hs
  have hs' : ‖scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
      (truncateOperator period q u) (value period (truncateOperator period q v))‖ ≤
      sobolevEmbeddingConstant period q*‖v‖*‖value period u‖ := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (coordinate_norm_le 3 i)
        (sobolevEmbeddingConstant_nonneg period q))) (truncateOperator_bound period v)
      (norm_nonneg _) (sobolevEmbeddingConstant_nonneg period q)
  exact hC.trans ((mul_le_mul hCn hs' (norm_nonneg _) (by positivity)).trans_eq (by ring))

end EulerSobolevL2Stability
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact nonlinear correction differences and their genuine L² lower-order bounds. -/

noncomputable section

namespace EulerCorrectionDifference

open MeasureTheory EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSobolevL2Product EulerSobolevTransport EulerCorrectionOperators
  EulerSobolevCoefficientPressure EulerSobolevL2Stability
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual lower-order part of the difference of two correction equations. -/
def differenceRemainder {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (u v : SobolevSpace period (q+1)) : SobolevSpace period q :=
  transportBilinear period hq (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (u-v) (D.approximation t+v) +
    coefficientSobolevOperator period (D.linear.jet t) (truncateOperator period q (u-v)) +
    algebraicBilinear period hq (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
      (D.approximation t+u) (u-v) +
    algebraicBilinear period hq (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
      (u-v) (D.approximation t+v)

/-- Exact bilinear subtraction exposes one cancellable top transport and the actual lower-order difference. -/
theorem rawSource_sub {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (u v : SobolevSpace period (q+1)) :
    D.rawSource period hq t u-D.rawSource period hq t v =
      transportBilinear period hq (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (D.approximation t+u) (u-v)+
      differenceRemainder period D hq t u v := by
  let B := eulerBilinear period hq (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
  let A := (coefficientSobolevOperator period (D.linear.jet t)).comp (truncateOperator period q)
  change (D.residual t+linearize B A (D.approximation t) u+B u u)-
    (D.residual t+linearize B A (D.approximation t) v+B v v)=_
  dsimp only [B,A]
  simp only [differenceRemainder,linearize_apply,eulerBilinear,add_apply,map_add,map_sub,sub_apply,
    ContinuousLinearMap.comp_apply]
  abel

/-- The actual algebraic quadratic term has an L² bound in its second input. -/
theorem algebraic_norm {q : ℕ} (hq : 6 ≤ q) (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, CoefficientJet period standardDirection q (C i))
    (u v : SobolevSpace period (q+1)) :
    ‖value period (algebraicBilinear period hq (fun i => coefficientSobolevOperator period (K i)) u v)‖ ≤
      ((∑ i : Fin 3, ((C i).bound : ℝ))*sobolevEmbeddingConstant period q)*‖u‖*‖value period v‖ := by
  rw [algebraicBilinear_apply]
  change ‖(valueOperator period q) (∑ i : Fin 3, _)‖ ≤ _
  rw [map_sum]
  change ‖∑ i : Fin 3, value period (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v))‖ ≤ _
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    coordinate_coefficient_norm period hq (C i) (K i) i u v))
  simpa only [Finset.sum_mul] using h

/-- The same actual algebraic quadratic term has an L² bound in its first input. -/
theorem algebraic_reverse_norm {q : ℕ} (hq : 6 ≤ q) (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, CoefficientJet period standardDirection q (C i))
    (u v : SobolevSpace period (q+1)) :
    ‖value period (algebraicBilinear period hq (fun i => coefficientSobolevOperator period (K i)) u v)‖ ≤
      ((∑ i : Fin 3, ((C i).bound : ℝ))*sobolevEmbeddingConstant period q)*‖v‖*‖value period u‖ := by
  rw [algebraicBilinear_apply]
  change ‖(valueOperator period q) (∑ i : Fin 3, _)‖ ≤ _
  rw [map_sum]
  change ‖∑ i : Fin 3, value period (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v))‖ ≤ _
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    coordinate_coefficient_reverse_norm period hq (C i) (K i) i u v))
  simpa only [Finset.sum_mul] using h

/-- The actual lower-order nonlinear difference is Lipschitz in L² with only fixed higher Sobolev norms in the coefficient. -/
theorem differenceRemainder_norm {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (u v : SobolevSpace period (q+1)) :
    ‖value period (differenceRemainder period D hq t u v)‖ ≤
      (((D.linear.coefficient t).bound : ℝ)+
        4*sobolevEmbeddingConstant period q*‖D.approximation t+v‖+
        (∑ i : Fin 3, (((D.quadratic i).coefficient t).bound : ℝ))*sobolevEmbeddingConstant period q*
          (‖D.approximation t+u‖+‖D.approximation t+v‖))*‖value period (u-v)‖ := by
  let d := u-v
  let L := velocityComponents D.κ D.direction
  let hL := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  let C := fun i => coefficientSobolevOperator period ((D.quadratic i).jet t)
  have htrans := transport_reverse_norm period hq L hL d (D.approximation t+v)
  have halg1 := algebraic_norm period hq (fun i => (D.quadratic i).coefficient t)
    (fun i => (D.quadratic i).jet t) (D.approximation t+u) d
  have halg2 := algebraic_reverse_norm period hq (fun i => (D.quadratic i).coefficient t)
    (fun i => (D.quadratic i).jet t) d (D.approximation t+v)
  have hlin : ‖value period (coefficientSobolevOperator period (D.linear.jet t) (truncateOperator period q d))‖ ≤
      ((D.linear.coefficient t).bound : ℝ)*‖value period d‖ := by
    rw [coefficientSobolevOperator_value,value_truncateOperator]
    exact ((D.linear.coefficient t).operator.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (EulerLiftedPressure.coefficientOperator_norm_le
        (D.linear.coefficient t).coefficient (D.linear.coefficient t).measurable
        (D.linear.coefficient t).bound (D.linear.coefficient t).norm_bound) (norm_nonneg _))
  have hsum : ‖value period (differenceRemainder period D hq t u v)‖ ≤
      ‖value period (transportBilinear period hq L hL d (D.approximation t+v))‖+
      ‖value period (coefficientSobolevOperator period (D.linear.jet t) (truncateOperator period q d))‖+
      ‖value period (algebraicBilinear period hq C (D.approximation t+u) d)‖+
      ‖value period (algebraicBilinear period hq C d (D.approximation t+v))‖ := by
    change ‖(_+_+_+_ : LiftL2 period)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  exact hsum.trans ((add_le_add (add_le_add (add_le_add htrans hlin) halg1) halg2).trans_eq (by dsimp [d]; ring))

end EulerCorrectionDifference
end
end EulerChunkUnit

section EulerChunkUnit

/-! The exact viscosity-difference equation of two genuine nonlinear mild corrections. -/

noncomputable section

namespace EulerCorrectionDifferencePDE

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerQuadraticSource EulerCorrectionContinuation EulerCorrectionDifference EulerSobolevTransport
  EulerSobolevMetricTransport EulerSobolevHeatGenerator EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The existing Sobolev normed-group instance, fixed explicitly for difference-equation elaboration. -/
local instance differenceSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The existing real Sobolev module instance, fixed explicitly for difference-equation elaboration. -/
local instance differenceSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The literal right side of the viscosity-difference equation, including its genuine pressure difference. -/
def differenceRhs {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (ν μ : ℝ) (t : T)
    (u v : SobolevSpace period (q+1)) : LiftL2 period :=
  ν • laplacianEvaluation period (q+1) (by omega) (u-v)+
    (ν-μ) • laplacianEvaluation period (q+1) (by omega) v-
    value period (transportBilinear period hq (velocityComponents D.κ D.direction)
      (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (D.approximation t+u) (u-v))-
    value period (differenceRemainder period D hq t u v)-
    (D.metric.coefficient t).operator (value period (D.pressure period hq t u)-value period (D.pressure period hq t v))

/-- Exact vector subtraction for a bilinear evolution with two viscosities. -/
theorem vector_difference_identity {H : Type*} [AddCommGroup H] [Module ℝ H]
    (ν μ : ℝ) (a b ru rv top rem pu pv : H) (hraw : ru-rv=top+rem) :
    ν • (a-b)+(ν-μ) • b-top-rem-(pu-pv) =
      (ν • a-ru-pu)-(μ • b-rv-pv) := by
  have hr : ru=rv+(top+rem) := (sub_eq_iff_eq_add.mp hraw).trans (add_comm _ _)
  rw [hr,smul_sub,sub_smul]
  abel

/-- The exposed difference equation is exactly the subtraction of the two actual PDE right sides. -/
theorem differenceRhs_eq_sub {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (ν μ : ℝ) (t : T)
    (u v : SobolevSpace period (q+1)) :
    differenceRhs period D hq ν μ t u v =
      (ν • laplacianEvaluation period (q+1) (by omega) u-value period (D.rawSource period hq t u)-
        (D.metric.coefficient t).operator (value period (D.pressure period hq t u)))-
      (μ • laplacianEvaluation period (q+1) (by omega) v-value period (D.rawSource period hq t v)-
        (D.metric.coefficient t).operator (value period (D.pressure period hq t v))) := by
  have hraw := congrArg (valueOperator period q) (rawSource_sub period D hq t u v)
  change value period (D.rawSource period hq t u)-value period (D.rawSource period hq t v) =
    value period (transportBilinear period hq (velocityComponents D.κ D.direction)
      (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
      (D.approximation t+u) (u-v))+value period (differenceRemainder period D hq t u v) at hraw
  have hlap := (laplacianEvaluation period (q+1) (by omega)).map_sub u v
  have hp := (D.metric.coefficient t).operator.map_sub
    (value period (D.pressure period hq t u)) (value period (D.pressure period hq t v))
  unfold differenceRhs
  rw [hlap,hp]
  exact vector_difference_identity ν μ _ _ _ _ _ _ _ _ hraw

/-- Subtracting two actual mild correction equations gives the literal transport-pressure-heat difference equation. -/
theorem correction_difference_hasDerivAt {q : ℕ} (hq : 6 ≤ q) (ν μ : ℝ) (hν : 0 < ν) (hμ : 0 < μ)
    (T : ℝ) (hT : 0 ≤ T) (D : CorrectionData period q (Icc (0 : ℝ) T))
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hu : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl (D.coefficients period hq) 0 u t)
    (hv : ∀ t, v t = quadraticDuhamel period μ hμ hT le_rfl (D.coefficients period hq) 0 v t)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => value period (extendPath T hT u s)-value period (extendPath T hT v s))
      (differenceRhs period D hq ν μ ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩) (v ⟨t,ht.1.le,ht.2.le⟩)) t := by
  have hu' := correction_mild_hasDerivAt period hq ν hν hT le_rfl D u hu t ht
  have hv' := correction_mild_hasDerivAt period hq μ hμ hT le_rfl D v hv t ht
  apply (hu'.sub hv').congr_deriv
  exact (differenceRhs_eq_sub period D hq ν μ ⟨t,ht.1.le,ht.2.le⟩ _ _).symm

end EulerCorrectionDifferencePDE
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed, actual coefficient budgets for L² viscosity stability. -/

noncomputable section

namespace EulerCorrectionStabilityConstants

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerCorrectionDifference EulerSobolevL2Product
open scoped Topology

/-- The fixed L² Lipschitz coefficient of all non-top-transport difference terms. -/
def lowerConstant (period : ℝ) [Fact (0 < period)] (q : ℕ) (A0 A2 Z R : ℝ) : ℝ :=
  A0+(4+2*A2)*sobolevEmbeddingConstant period q*(Z+R)

/-- A fixed pointwise bound for the actual background-plus-error advecting velocity. -/
def velocityBound (period : ℝ) [Fact (0 < period)] (q : ℕ) (Z R : ℝ) : ℝ :=
  sobolevEmbeddingConstant period q*(Z+R)

/-- The squared-metric growth coefficient after the genuine transport and heat cancellations. -/
def growthConstant (c Kb Kx Kt V L : ℝ) : ℝ :=
  (Kt+2*Kx*V+4*Kx^2/c^2+2*Kb*L+1)/c^2

/-- The fixed coefficient of the squared viscosity difference. -/
def defectConstant (Kb R : ℝ) : ℝ := (Kb*(4*R))^2

variable (period : ℝ) [Fact (0 < period)]

/-- Nonnegative actual coefficient and norm budgets give a nonnegative lower-order Lipschitz constant. -/
theorem lowerConstant_nonneg (q : ℕ) (A0 A2 Z R : ℝ)
    (hA0 : 0 ≤ A0) (hA2 : 0 ≤ A2) (hZ : 0 ≤ Z) (hR : 0 ≤ R) :
    0 ≤ lowerConstant period q A0 A2 Z R := by
  unfold lowerConstant
  have := sobolevEmbeddingConstant_nonneg period q
  positivity

/-- The actual pointwise velocity budget is nonnegative. -/
theorem velocityBound_nonneg (q : ℕ) (Z R : ℝ) (hZ : 0 ≤ Z) (hR : 0 ≤ R) :
    0 ≤ velocityBound period q Z R :=
  mul_nonneg (sobolevEmbeddingConstant_nonneg period q) (add_nonneg hZ hR)

/-- Actual higher Sobolev and coefficient bounds give the lower-order difference estimate in L². -/
theorem differenceRemainder_uniform {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T)
    (u v : SobolevSpace period (q+1)) (A0 A2 Z R : ℝ)
    (hA0 : ((D.linear.coefficient t).bound : ℝ) ≤ A0)
    (hA2 : (∑ i : Fin 3, (((D.quadratic i).coefficient t).bound : ℝ)) ≤ A2)
    (hZ : ‖D.approximation t‖ ≤ Z) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖value period (differenceRemainder period D hq t u v)‖ ≤
      lowerConstant period q A0 A2 Z R*‖value period (u-v)‖ := by
  have hz0 := (norm_nonneg (D.approximation t)).trans hZ
  have hr0 := (norm_nonneg u).trans hu
  have ha20 : 0 ≤ A2 := (Finset.sum_nonneg (fun i _ => ((D.quadratic i).coefficient t).bound.coe_nonneg)).trans hA2
  have hzu : ‖D.approximation t+u‖ ≤ Z+R := (norm_add_le _ _).trans (add_le_add hZ hu)
  have hzv : ‖D.approximation t+v‖ ≤ Z+R := (norm_add_le _ _).trans (add_le_add hZ hv)
  apply (differenceRemainder_norm period D hq t u v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hzv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (sobolevEmbeddingConstant_nonneg period q))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hA2 (sobolevEmbeddingConstant_nonneg period q))
    (add_le_add hzu hzv) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg ha20 (sobolevEmbeddingConstant_nonneg period q))
  unfold lowerConstant
  nlinarith

omit [Fact (0 < period)] in
/-- The actual fixed growth coefficient is nonnegative. -/
theorem growthConstant_nonneg (c Kb Kx Kt V L : ℝ)
    (hKb : 0 ≤ Kb) (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt) (hV : 0 ≤ V) (hL : 0 ≤ L) :
    0 ≤ growthConstant c Kb Kx Kt V L := by unfold growthConstant; positivity

end EulerCorrectionStabilityConstants
end
end EulerChunkUnit

section EulerChunkUnit

/-! Squared metric stability with a viscosity-sized source, including zero energy. -/

noncomputable section

namespace EulerSquaredMetricStability

open MeasureTheory Set InnerProductSpace Real EulerMetricEnergyEvolution
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A literal transport-pressure-heat equation gives a squared metric differential bound without differentiating a zero norm. -/
theorem metric_derivative_bound (K : ℝ → H →L[ℝ] H) (e : ℝ → H)
    (t ν c β h L ε M : ℝ) (K' : H →L[ℝ] H) (e' transport pressure forcing lap : H)
    (hc : 0 < c) (hν : 0 ≤ ν) (hβ : 0 ≤ β) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hK : HasDerivAt K K' t) (he : HasDerivAt e e' t)
    (hsym : ∀ v w, ⟪K t v,w⟫_ℝ = ⟪v,K t w⟫_ℝ)
    (hcoer : c^2*‖e t‖^2 ≤ ⟪K t (e t),e t⟫_ℝ)
    (heq : e'+transport+pressure=forcing+ν • lap)
    (hp : ⟪K t (e t),pressure⟫_ℝ=0)
    (ht : |⟪K t (e t),transport⟫_ℝ| ≤ β*‖e t‖^2)
    (hlap : ⟪K t (e t),lap⟫_ℝ ≤ h*‖e t‖^2)
    (hf : ‖forcing‖ ≤ L*‖e t‖+ε*M) :
    deriv (fun s => ⟪K s (e s),e s⟫_ℝ) t ≤
      ((‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)/c^2)*⟪K t (e t),e t⟫_ℝ+
        (‖K t‖*M)^2*ε^2 := by
  have hd := metric_energy_evolution K e t K' e' transport pressure (forcing+ν • lap) hK he hsym heq hp
  rw [hd.deriv]
  have hb := energy_derivative_bound (K t) K' (e t) transport forcing β hβ ht
  have hheat := mul_le_mul_of_nonneg_left hlap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν)
  have hforce := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*‖K t‖*‖e t‖)
  have hy := sq_nonneg (‖e t‖-‖K t‖*M*ε)
  have hraw : ⟪K' (e t),e t⟫_ℝ+2*⟪K t (e t),forcing+ν • lap⟫_ℝ-2*⟪K t (e t),transport⟫_ℝ ≤
      (‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)*‖e t‖^2+(‖K t‖*M)^2*ε^2 := by
    rw [inner_add_right,real_inner_smul_right]
    nlinarith
  have hn : ‖e t‖^2 ≤ ⟪K t (e t),e t⟫_ℝ/c^2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith [hcoer])
  have ha : 0 ≤ ‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1 := by positivity
  calc
    _ ≤ (‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)*‖e t‖^2+(‖K t‖*M)^2*ε^2 := hraw
    _ ≤ (‖K'‖+2*β+2*ν*h+2*‖K t‖*L+1)*(⟪K t (e t),e t⟫_ℝ/c^2)+(‖K t‖*M)^2*ε^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hn ha) le_rfl
    _ = _ := by ring

/-- A genuine interior differential inequality yields a finite-interval linear-growth bound, including both endpoints. -/
theorem linear_growth_bound (E E' : ℝ → ℝ) (A B T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hcont : ContinuousOn E (Icc 0 T)) (hzero : E 0 ≤ 0)
    (hder : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, E' t ≤ A*E t+B) :
    ∀ t ∈ Icc 0 T, E t ≤ B*T*exp (A*T) := by
  let F := fun t : ℝ => exp (-A*t)*E t-B*t
  have hFc : ContinuousOn F (Icc 0 T) :=
    (((Real.continuous_exp.comp (show Continuous (fun t : ℝ => -A*t) from continuous_const.mul continuous_id)).continuousOn).mul hcont).sub
      (continuous_const.mul continuous_id).continuousOn
  have hFd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt F (exp (-A*t)*(E' t-A*E t)-B) t := by
    have hlin : HasDerivAt (fun s : ℝ => -A*s) (-A) t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (-A)
    have hlast : HasDerivAt (fun s : ℝ => B*s) B t := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul B
    exact ((hlin.exp.mul (hder t ht)).sub hlast).congr_deriv (by ring)
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hFc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hFd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hFd t ht).deriv]
      have h := mul_le_mul_of_nonneg_left (hineq t ht) (exp_pos (-A*t)).le
      have hexp : exp (-A*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hBexp := mul_le_mul_of_nonneg_right hexp hB
      nlinarith
  intro t ht
  have hF := hanti ⟨le_rfl,hT⟩ ht ht.1
  have hscaled : exp (-A*t)*E t ≤ B*t := by
    dsimp [F] at hF
    simp only [mul_zero,exp_zero,one_mul,sub_zero] at hF
    linarith
  have heq : exp (A*t)*exp (-A*t)=1 := by rw [← exp_add,show A*t+ -A*t=0 by ring,exp_zero]
  have hE : E t ≤ B*t*exp (A*t) := by
    have h := mul_le_mul_of_nonneg_left hscaled (exp_pos (A*t)).le
    calc
      E t = exp (A*t)*(exp (-A*t)*E t) := by rw [← mul_assoc,heq,one_mul]
      _ ≤ exp (A*t)*(B*t) := h
      _ = _ := by ring
  exact hE.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hB)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA))
    (exp_pos _).le (mul_nonneg hB hT))

end EulerSquaredMetricStability
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual pointwise squared metric energy for the difference of viscous corrections. -/

noncomputable section

namespace EulerSobolevDifferenceEnergy

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerSpatialSobolevInverse EulerCylinderSobolevSpace EulerCorrectionOperators EulerCorrectionDifference
  EulerCorrectionStabilityConstants EulerSobolevTransport
  EulerSobolevMetricTransport EulerSobolevHeatGenerator EulerMetricHeatEnergy EulerSobolevL2Product
  EulerSquaredMetricStability
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The existing Sobolev normed-group instance for the actual difference-energy calculation. -/
local instance energySobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The existing real Sobolev module instance for the actual difference-energy calculation. -/
local instance energySobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual Hq transport has the uniform variable-metric pairing bound used for viscosity differences. -/
theorem difference_transport_bound {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (K : SmoothCoefficient period)
    (u v : SobolevSpace period (q+1)) (Kx Z R : ℝ)
    (hKx : (K.firstBound : ℝ) ≤ Kx) (hZ : ‖D.approximation t‖ ≤ Z) (hu : ‖u‖ ≤ R)
    (hsym : ∀ x a b, ⟪K.coefficient x a,b⟫_ℝ=⟪a,K.coefficient x b⟫_ℝ)
    (hz : value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : value period u ∈ divergenceFreeSpace period D.κ D.direction) :
    |⟪K.operator (value period (u-v)),value period (transportBilinear period hq
      (velocityComponents D.κ D.direction) (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
      (D.approximation t+u) (u-v))⟫_ℝ| ≤ Kx*velocityBound period q Z R*‖value period (u-v)‖^2 := by
  have hz0 := (norm_nonneg (D.approximation t)).trans hZ
  have hr0 := (norm_nonneg u).trans hu
  have hV := velocityBound_nonneg period q Z R hz0 hr0
  let z := truncateOperator period q (D.approximation t+u)
  have hzB : ∀ᵐ x ∂liftMeasure period, ‖value period z x‖ ≤ (velocityBound period q Z R).toNNReal := by
    filter_upwards [value_ae_bound period (by omega : 3 ≤ q) z] with x hx
    rw [Real.coe_toNNReal _ hV]
    apply hx.trans
    unfold velocityBound
    apply mul_le_mul_of_nonneg_left _ (sobolevEmbeddingConstant_nonneg period q)
    exact (truncateOperator_bound period (D.approximation t+u)).trans ((norm_add_le _ _).trans (add_le_add hZ hu))
  have hzd : value period z ∈ divergenceFreeSpace period D.κ D.direction := by
    change value period (D.approximation t)+value period u ∈ _
    exact (divergenceFreeSpace period D.κ D.direction).add_mem hz hud
  have h := metric_transport_bound period (by omega : 3 ≤ q) D.κ D.direction K z
    (restrictOperator period (by omega : 1 ≤ q+1) (u-v)) hsym hzd (velocityBound period q Z R).toNNReal hzB
  rw [transportBilinear_eq_transportOperator period hq D.κ D.direction D.scale_bound D.direction_bound]
  apply h.trans
  rw [Real.coe_toNNReal _ hV]
  have hKx0 := K.firstBound.coe_nonneg.trans hKx
  have hd := add_le_add D.scale_bound D.direction_bound
  have hprod := mul_le_mul hKx hd (add_nonneg (abs_nonneg _) (norm_nonneg _)) hKx0
  have hβ : (1/2 : ℝ)*K.firstBound*((|D.κ|+‖D.direction‖)*velocityBound period q Z R) ≤
      Kx*velocityBound period q Z R := by
    have hh := mul_le_mul_of_nonneg_right hprod hV
    nlinarith
  exact mul_le_mul_of_nonneg_right hβ (sq_nonneg _)

/-- The actual Sobolev Laplacian has the fixed metric heat bound obtained by integration by parts. -/
theorem difference_heat_bound {q : ℕ} (hq : 2 ≤ q) (K : SmoothCoefficient period)
    (u : SobolevSpace period q) (c Kx : ℝ) (hc : 0 < c)
    (hKx : (K.firstBound : ℝ) ≤ Kx)
    (hpos : ∀ x a, c^2*‖a‖^2 ≤ ⟪K.coefficient x a,a⟫_ℝ) :
    ⟪K.operator (value period u),laplacianEvaluation period q hq u⟫_ℝ ≤
      (2*Kx^2/c^2)*‖value period u‖^2 := by
  rw [laplacianEvaluation_eq_jet]
  have h := metric_heat_bound period K (value period u)
    (EulerH6Pressure.SpatialJet.restrict (toJet period u) 2 hq) c hc hpos
  have hd : 0 ≤ ∑ i : Fin 4, ‖(EulerH6Pressure.SpatialJet.restrict (toJet period u) 2 hq).word (fun _ : Fin 1 => i)‖^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq : (K.firstBound : ℝ)^2 ≤ Kx^2 := by nlinarith [K.firstBound.coe_nonneg]
  have hcoef := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg c)
  have hprod := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖value period u‖)
  nlinarith [sq_nonneg c]

end EulerSobolevDifferenceEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual nonlinear viscosity-difference PDE implies a fixed squared metric energy inequality. -/

noncomputable section

namespace EulerCorrectionDifferenceMetric

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerSpatialSobolevInverse EulerCylinderSobolevSpace EulerCorrectionOperators EulerCorrectionDifference
  EulerCorrectionDifferencePDE EulerCorrectionStabilityConstants EulerSobolevTransport
  EulerSobolevMetricTransport EulerSobolevHeatGenerator EulerMetricHeatEnergy EulerSobolevL2Product
  EulerSquaredMetricStability EulerSobolevDifferenceEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The existing Sobolev normed-group instance for the literal metric difference equation. -/
local instance metricSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The existing real Sobolev module instance for the literal metric difference equation. -/
local instance metricSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual correction-difference PDE gives the quantitative squared L² metric bound, with no assumed energy inequality. -/
theorem difference_metric_deriv_bound {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (τ : T)
    (u v : SobolevSpace period (q+1)) (A : SmoothCoefficient period)
    (K : ℝ → LiftL2 period →L[ℝ] LiftL2 period) (e : ℝ → LiftL2 period)
    (t ν μ c Kb Kx Kt A0 A2 Z R : ℝ) (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (hc : 0 < c) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hKv : K t=A.operator) (hev : e t=value period (u-v))
    (hK : HasDerivAt K K' t) (he : HasDerivAt e (differenceRhs period D hq ν μ τ u v) t)
    (hKb : ‖A.operator‖ ≤ Kb) (hKx : (A.firstBound : ℝ) ≤ Kx) (hKt : ‖K'‖ ≤ Kt)
    (hA0 : ((D.linear.coefficient τ).bound : ℝ) ≤ A0)
    (hA2 : (∑ i : Fin 3, (((D.quadratic i).coefficient τ).bound : ℝ)) ≤ A2)
    (hZ : ‖D.approximation τ‖ ≤ Z) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hsym : ∀ x a b, ⟪A.coefficient x a,b⟫_ℝ=⟪a,A.coefficient x b⟫_ℝ)
    (hpos : ∀ x a, c^2*‖a‖^2 ≤ ⟪A.coefficient x a,a⟫_ℝ)
    (hinv : ∀ x a, A.coefficient x ((D.metric.coefficient τ).coefficient x a)=a)
    (hz : value period (D.approximation τ) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : value period u ∈ divergenceFreeSpace period D.κ D.direction)
    (hvd : value period v ∈ divergenceFreeSpace period D.κ D.direction) :
    deriv (fun s => ⟪K s (e s),e s⟫_ℝ) t ≤
      growthConstant c Kb Kx Kt (velocityBound period q Z R) (lowerConstant period q A0 A2 Z R)*
        ⟪K t (e t),e t⟫_ℝ+defectConstant Kb R*|ν-μ|^2 := by
  let d := u-v
  let top := value period (transportBilinear period hq (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (D.approximation τ+u) d)
  let p := value period (D.pressure period hq τ u)-value period (D.pressure period hq τ v)
  let F := -value period (differenceRemainder period D hq τ u v)+
    (ν-μ) • laplacianEvaluation period (q+1) (by omega) v
  let L := lowerConstant period q A0 A2 Z R
  let V := velocityBound period q Z R
  have hr0 := (norm_nonneg u).trans hu
  have hz0 := (norm_nonneg (D.approximation τ)).trans hZ
  have ha00 := (D.linear.coefficient τ).bound.coe_nonneg.trans hA0
  have ha20 := (Finset.sum_nonneg (fun i _ => ((D.quadratic i).coefficient τ).bound.coe_nonneg)).trans hA2
  have hL : 0 ≤ L := lowerConstant_nonneg period q A0 A2 Z R ha00 ha20 hz0 hr0
  have hV : 0 ≤ V := velocityBound_nonneg period q Z R hz0 hr0
  have hkx0 := A.firstBound.coe_nonneg.trans hKx
  have hkb0 := (norm_nonneg A.operator).trans hKb
  have hkt0 := (norm_nonneg K').trans hKt
  have heq : differenceRhs period D hq ν μ τ u v+top+(D.metric.coefficient τ).operator p =
      F+ν • laplacianEvaluation period (q+1) (by omega) d := by
    dsimp only [differenceRhs,top,p,F,d]
    abel
  have hdiv : value period d ∈ divergenceFreeSpace period D.κ D.direction :=
    (divergenceFreeSpace period D.κ D.direction).sub_mem hud hvd
  have hpgrad : p ∈ gradientSpace period D.κ D.direction :=
    (gradientSpace period D.κ D.direction).sub_mem (D.pressure_mem_gradient period hq τ u)
      (D.pressure_mem_gradient period hq τ v)
  have hp : ⟪K t (e t),(D.metric.coefficient τ).operator p⟫_ℝ=0 := by
    rw [hKv,hev]
    exact metric_pressure_cancellation period D.κ D.direction A.coefficient (D.metric.coefficient τ).coefficient
      A.measurable (D.metric.coefficient τ).measurable A.bound (D.metric.coefficient τ).bound
      A.norm_bound (D.metric.coefficient τ).norm_bound hsym hinv hdiv hpgrad
  have ht : |⟪K t (e t),top⟫_ℝ| ≤ (Kx*V)*‖e t‖^2 := by
    rw [hKv,hev]
    exact difference_transport_bound period D hq τ A u v Kx Z R hKx hZ hu hsym hz hud
  have hheat : ⟪K t (e t),laplacianEvaluation period (q+1) (by omega) d⟫_ℝ ≤
      (2*Kx^2/c^2)*‖e t‖^2 := by
    rw [hKv,hev]
    exact difference_heat_bound period (by omega : 2 ≤ q+1) A d c Kx hc hKx hpos
  have hforce : ‖F‖ ≤ L*‖e t‖+|ν-μ| *(4*R) := by
    rw [hev]
    have hrem := differenceRemainder_uniform period D hq τ u v A0 A2 Z R hA0 hA2 hZ hu hv
    have hlap := (laplacianEvaluation_bound period (by omega : 2 ≤ q+1) v).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 4))
    have hh := norm_add_le (-value period (differenceRemainder period D hq τ u v))
      ((ν-μ) • laplacianEvaluation period (q+1) (by omega) v)
    rw [norm_neg,norm_smul,Real.norm_eq_abs] at hh
    exact hh.trans (add_le_add hrem (mul_le_mul_of_nonneg_left hlap (abs_nonneg _)))
  have hcoer : c^2*‖e t‖^2 ≤ ⟪K t (e t),e t⟫_ℝ := by
    rw [hKv]
    exact coefficientOperator_coercive A.coefficient A.measurable A.bound A.norm_bound (c^2) hpos (e t)
  have hsymL : ∀ a b, ⟪K t a,b⟫_ℝ=⟪a,K t b⟫_ℝ := by
    rw [hKv]
    exact coefficientOperator_inner_swap A.coefficient A.measurable A.bound A.norm_bound hsym
  have hgen := metric_derivative_bound K e t ν c (Kx*V) (2*Kx^2/c^2) L |ν-μ| (4*R) K'
    (differenceRhs period D hq ν μ τ u v) top ((D.metric.coefficient τ).operator p) F
    (laplacianEvaluation period (q+1) (by omega) d) hc hν (mul_nonneg hkx0 hV) (by positivity) hL
    hK he hsymL hcoer heq hp ht hheat hforce
  have he0 : 0 ≤ ⟪K t (e t),e t⟫_ℝ := (mul_nonneg (sq_nonneg c) (sq_nonneg ‖e t‖)).trans hcoer
  have hkn : ‖K t‖ ≤ Kb := by rw [hKv]; exact hKb
  have hg : (‖K'‖+2*(Kx*V)+2*ν*(2*Kx^2/c^2)+2*‖K t‖*L+1)/c^2 ≤
      growthConstant c Kb Kx Kt V L := by
    unfold growthConstant
    apply div_le_div_of_nonneg_right _ (sq_nonneg c)
    have hh : 2*ν*(2*Kx^2/c^2) ≤ 4*Kx^2/c^2 := by
      calc
        _ = ν*(4*Kx^2/c^2) := by ring
        _ ≤ 1*(4*Kx^2/c^2) := mul_le_mul_of_nonneg_right hν1 (by positivity)
        _ = _ := one_mul _
    have hk : 2*‖K t‖*L ≤ 2*Kb*L := by
      have h := mul_le_mul_of_nonneg_right hkn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
      nlinarith only [h]
    have hsum := add_le_add (add_le_add (add_le_add hKt (le_refl (2*(Kx*V)))) hh) hk
    exact (add_le_add hsum (le_refl 1)).trans_eq (by ring)
  have hd : (‖K t‖*(4*R))^2 ≤ defectConstant Kb R := by
    have h := mul_le_mul_of_nonneg_right hkn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr0)
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg (K t))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr0)) h 2
  exact hgen.trans (add_le_add (mul_le_mul_of_nonneg_right hg he0)
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))

end EulerCorrectionDifferenceMetric
end
end EulerChunkUnit

section EulerChunkUnit

/-! Concrete coefficient and inverse-metric data for actual vanishing-viscosity stability. -/

noncomputable section

namespace EulerCorrectionStabilityBudget

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerCorrectionStabilityConstants EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual coefficient and inverse-metric budgets for L² comparison; no PDE estimate or solution comparison is a field. -/
structure StabilityBudget {q : ℕ} {T : ℝ} (hT : 0 ≤ T) (D : CorrectionData period q (Icc (0 : ℝ) T)) where
  /-- The actual inverse metric coefficient. -/
  metric : Icc (0 : ℝ) T → SmoothCoefficient period
  /-- The actual metric multiplier is continuous in time. -/
  continuous : Continuous (fun t => (metric t).operator)
  /-- The genuine time derivative of the metric multiplier. -/
  derivative : C(Icc (0 : ℝ) T,LiftL2 period →L[ℝ] LiftL2 period)
  /-- Interior differentiation of the actual metric path. -/
  hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt
    (fun s => (metric (projIcc 0 T hT s)).operator) (extendPath T hT derivative t) t
  /-- Positive square-root coercivity constant. -/
  c : ℝ
  /-- Strict coercivity. -/
  c_pos : 0 < c
  /-- Pointwise metric symmetry. -/
  symmetric : ∀ t x a b, ⟪(metric t).coefficient x a,b⟫_ℝ=⟪a,(metric t).coefficient x b⟫_ℝ
  /-- Pointwise positive lower bound. -/
  coercive : ∀ t x a, c^2*‖a‖^2 ≤ ⟪(metric t).coefficient x a,a⟫_ℝ
  /-- The actual metric inverts the pressure coefficient. -/
  inverse : ∀ t x a, (metric t).coefficient x ((D.metric.coefficient t).coefficient x a)=a
  /-- Uniform metric operator bound. -/
  bound : ℝ
  /-- Uniform metric first spatial derivative bound. -/
  first : ℝ
  /-- Uniform metric time derivative bound. -/
  time : ℝ
  /-- Uniform linear-coefficient bound. -/
  linear : ℝ
  /-- Uniform sum of quadratic-coefficient bounds. -/
  quadratic : ℝ
  /-- The actual metric operator satisfies its budget. -/
  bound_le : ∀ t, ‖(metric t).operator‖ ≤ bound
  /-- The actual first spatial derivative witness satisfies its budget. -/
  first_le : ∀ t, ((metric t).firstBound : ℝ) ≤ first
  /-- The actual time derivative satisfies its budget. -/
  time_le : ∀ t, ‖derivative t‖ ≤ time
  /-- The actual linear coefficient satisfies its budget. -/
  linear_le : ∀ t, ((D.linear.coefficient t).bound : ℝ) ≤ linear
  /-- The actual quadratic coefficients satisfy their common budget. -/
  quadratic_le : ∀ t, (∑ i : Fin 3, (((D.quadratic i).coefficient t).bound : ℝ)) ≤ quadratic

/-- The actual continuous metric multiplier path determined by the concrete budget. -/
def StabilityBudget.operatorPath {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period q (Icc (0 : ℝ) T)} (B : StabilityBudget period hT D) :
    C(Icc (0 : ℝ) T,LiftL2 period →L[ℝ] LiftL2 period) := ⟨fun t => (B.metric t).operator,B.continuous⟩

/-- The fixed squared-energy growth coefficient obtained from the actual background path and a solution norm bound. -/
def StabilityBudget.growth {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period q (Icc (0 : ℝ) T)} (B : StabilityBudget period hT D) (R : ℝ) : ℝ :=
  growthConstant B.c B.bound B.first B.time (velocityBound period q ‖D.approximation‖ R)
    (lowerConstant period q B.linear B.quadratic ‖D.approximation‖ R)

/-- The explicit finite-interval Lipschitz coefficient for viscosity in continuous L². -/
def StabilityBudget.comparisonConstant {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period q (Icc (0 : ℝ) T)} (B : StabilityBudget period hT D) (R : ℝ) : ℝ :=
  Real.sqrt (defectConstant B.bound R*T*Real.exp (B.growth period R*T))/B.c

/-- All budget signs follow from the actual norm bounds on the nonempty time interval. -/
theorem StabilityBudget.nonneg {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period q (Icc (0 : ℝ) T)} (B : StabilityBudget period hT D) :
    0 ≤ B.bound ∧ 0 ≤ B.first ∧ 0 ≤ B.time ∧ 0 ≤ B.linear ∧ 0 ≤ B.quadratic := by
  let t : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  exact ⟨(norm_nonneg _).trans (B.bound_le t),
    (B.metric t).firstBound.coe_nonneg.trans (B.first_le t),
    (norm_nonneg _).trans (B.time_le t),
    (D.linear.coefficient t).bound.coe_nonneg.trans (B.linear_le t),
    (Finset.sum_nonneg (fun i _ => ((D.quadratic i).coefficient t).bound.coe_nonneg)).trans (B.quadratic_le t)⟩

/-- The actual fixed growth coefficient is nonnegative for every nonnegative solution bound. -/
theorem StabilityBudget.growth_nonneg {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period q (Icc (0 : ℝ) T)} (B : StabilityBudget period hT D) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ B.growth period R := by
  obtain ⟨hb,hf,ht,hl,hq⟩ := B.nonneg period
  exact growthConstant_nonneg B.c B.bound B.first B.time _ _ hb hf ht
    (velocityBound_nonneg period q ‖D.approximation‖ R (norm_nonneg D.approximation) hR)
    (lowerConstant_nonneg period q B.linear B.quadratic ‖D.approximation‖ R hl hq (norm_nonneg D.approximation) hR)

/-- The explicit comparison coefficient is nonnegative. -/
theorem StabilityBudget.comparisonConstant_nonneg {q : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {D : CorrectionData period q (Icc (0 : ℝ) T)} (B : StabilityBudget period hT D) (R : ℝ) :
    0 ≤ B.comparisonConstant period R := div_nonneg (Real.sqrt_nonneg _) B.c_pos.le

end EulerCorrectionStabilityBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine finite-interval Lipschitz comparison of actual correction solutions at different viscosities. -/

noncomputable section

namespace EulerCorrectionViscosityStability

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerCylinderSobolevSpace EulerCorrectionOperators EulerQuadraticSource EulerVolterraConvolution
  EulerSobolevHeat EulerCorrectionDifferencePDE EulerCorrectionDifferenceMetric EulerCorrectionStabilityConstants
  EulerCorrectionStabilityBudget EulerSquaredMetricStability EulerMetricEnergyEvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The existing Sobolev normed-group instance for the actual viscosity comparison. -/
local instance comparisonSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The existing real Sobolev module instance for the actual viscosity comparison. -/
local instance comparisonSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Two actual zero-initial correction mild solutions obey a pointwise L² Lipschitz estimate in viscosity.
The differential energy inequality is derived from their literal equations and the actual spatial cancellations. -/
theorem correction_viscosity_pointwise {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (ν μ : ℝ) (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1)
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (R : ℝ)
    (huR : ‖u‖ ≤ R) (hvR : ‖v‖ ≤ R)
    (hu : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl (D.coefficients period hq) 0 u t)
    (hv : ∀ t, v t = quadraticDuhamel period μ hμ hT le_rfl (D.coefficients period hq) 0 v t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∀ t, ‖value period (u t)-value period (v t)‖ ≤ B.comparisonConstant period R*|ν-μ| := by
  let K := fun s : ℝ => (B.metric (projIcc 0 T hT s)).operator
  let e := fun s : ℝ => value period (extendPath T hT u s)-value period (extendPath T hT v s)
  let E := fun s : ℝ => ⟪K s (e s),e s⟫_ℝ
  have hR : 0 ≤ R := (norm_nonneg u).trans huR
  have hKc : Continuous K := B.continuous.comp continuous_projIcc
  have hec : Continuous e := ((valueOperator period (q+1)).continuous.comp (extendPath_continuous T hT u)).sub
    ((valueOperator period (q+1)).continuous.comp (extendPath_continuous T hT v))
  have hEc : Continuous E := (hKc.clm_apply hec).inner (𝕜 := ℝ) hec
  have hKv (t : Icc (0 : ℝ) T) : K t.val=(B.metric t).operator := by
    simp only [K,projIcc_of_mem hT t.property]
  have hev (t : Icc (0 : ℝ) T) : e t.val=value period (u t-v t) := by
    change value period (u (projIcc 0 T hT t.val))-value period (v (projIcc 0 T hT t.val))=_
    rw [projIcc_of_mem hT t.property]
    rfl
  have hzero : E 0 ≤ 0 := by
    have hu0 := hu ⟨0,le_rfl,hT⟩
    have hv0 := hv ⟨0,le_rfl,hT⟩
    simp only [quadraticDuhamel,mul_zero,Real.toNNReal_zero,heatOperator_zero,
      intervalIntegral.integral_same,add_zero] at hu0 hv0
    have he0 : e 0=0 := by rw [hev ⟨0,le_rfl,hT⟩,hu0,hv0,sub_self]; rfl
    simp only [E,he0,map_zero,inner_zero_left,le_refl]
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt E (deriv E t) t := by
    let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
    have he' := correction_difference_hasDerivAt period hq ν μ hν hμ T hT D u v hu hv t ht
    have hs : ∀ a b, ⟪K t a,b⟫_ℝ=⟪a,K t b⟫_ℝ := by
      rw [hKv τ]
      exact coefficientOperator_inner_swap (B.metric τ).coefficient (B.metric τ).measurable
        (B.metric τ).bound (B.metric τ).norm_bound (B.symmetric τ)
    have hd := metric_energy_hasDerivAt K e t (extendPath T hT B.derivative t)
      (differenceRhs period D hq ν μ τ (u τ) (v τ)) (B.hasDeriv t ht) he' hs
    exact hd.differentiableAt.hasDerivAt
  have hineq (t : ℝ) (ht : t ∈ Ioo 0 T) :
      deriv E t ≤ B.growth period R*E t+defectConstant B.bound R*|ν-μ|^2 := by
    let τ : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
    have hd := correction_difference_hasDerivAt period hq ν μ hν hμ T hT D u v hu hv t ht
    have htime : ‖extendPath T hT B.derivative t‖ ≤ B.time := by
      change ‖B.derivative (projIcc 0 T hT t)‖ ≤ _
      exact B.time_le _
    exact difference_metric_deriv_bound period D hq τ (u τ) (v τ) (B.metric τ) K e t ν μ
      B.c B.bound B.first B.time B.linear B.quadratic ‖D.approximation‖ R (extendPath T hT B.derivative t)
      B.c_pos hν.le hν1 (hKv τ) (hev τ) (B.hasDeriv t ht) hd (B.bound_le τ) (B.first_le τ) htime
      (B.linear_le τ) (B.quadratic_le τ) (D.approximation.norm_coe_le_norm τ)
      ((u.norm_coe_le_norm τ).trans huR) ((v.norm_coe_le_norm τ).trans hvR)
      (B.symmetric τ) (B.coercive τ) (B.inverse τ) (hz τ) (hud τ) (hvd τ)
  have hbound := linear_growth_bound E (deriv E) (B.growth period R)
    (defectConstant B.bound R*|ν-μ|^2) T (B.growth_nonneg period R hR)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hT hEc.continuousOn hzero hder hineq
  intro t
  have hc : B.c^2*‖value period (u t-v t)‖^2 ≤ E t.val := by
    change _ ≤ ⟪K t.val (e t.val),e t.val⟫_ℝ
    rw [hKv t,hev t]
    exact coefficientOperator_coercive (B.metric t).coefficient (B.metric t).measurable
      (B.metric t).bound (B.metric t).norm_bound (B.c^2) (B.coercive t) _
  let P := defectConstant B.bound R*T*Real.exp (B.growth period R*T)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (sq_nonneg _) hT) (Real.exp_pos _).le
  have hsqrt := Real.sq_sqrt hP
  have heB : E t.val ≤ P*|ν-μ|^2 := (hbound t.val t.property).trans_eq (by dsimp [P]; ring)
  have hn : B.c*‖value period (u t-v t)‖ ≤ Real.sqrt P*|ν-μ| := by
    have hleft := mul_nonneg B.c_pos.le (norm_nonneg (value period (u t-v t)))
    have hright := mul_nonneg (Real.sqrt_nonneg P) (abs_nonneg (ν-μ))
    nlinarith
  change ‖value period (u t-v t)‖ ≤ B.comparisonConstant period R*|ν-μ|
  have hdiv : ‖value period (u t-v t)‖ ≤ (Real.sqrt P*|ν-μ|)/B.c :=
    (le_div_iff₀ B.c_pos).mpr (by nlinarith only [hn])
  exact hdiv.trans_eq (by unfold StabilityBudget.comparisonConstant; dsimp [P]; ring)

end EulerCorrectionViscosityStability
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine Cauchy convergence of uniformly bounded nonlinear viscous corrections in continuous cylinder L². -/

noncomputable section

namespace EulerViscosityCauchy

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerQuadraticSource EulerCorrectionStabilityBudget EulerCorrectionViscosityStability
open scoped Topology

/-- An actual Lipschitz comparison transfers Cauchy convergence between normed-valued sequences. -/
theorem cauchySeq_of_norm_le {X : Type*} [NormedAddCommGroup X]
    (u : ℕ → X) (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : CauchySeq a)
    (hbound : ∀ m n, ‖u m-u n‖ ≤ C*|a m-a n|) : CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hd : 0 < ε/(C+1) := div_pos hε (by linarith)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha (ε/(C+1)) hd
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hdist : |a m-a n| < ε/(C+1) := by simpa only [Real.dist_eq] using hN m hm n hn
  have h := mul_le_mul_of_nonneg_left hdist.le hC
  have hlast : C*(ε/(C+1)) < ε := by
    have hh : C/(C+1) < 1 := (div_lt_one (by linarith : 0 < C+1)).mpr (by linarith)
    have hm := mul_lt_mul_of_pos_right hh hε
    calc
      C*(ε/(C+1)) = (C/(C+1))*ε := by ring
      _ < 1*ε := hm
      _ = ε := one_mul ε
  exact (hbound m n).trans_lt (h.trans_lt hlast)

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine continuous L² path underlying a finite-Sobolev correction path. -/
def valuePath {q : ℕ} (T : ℝ) (u : C(Icc (0 : ℝ) T,SobolevSpace period q)) :
    C(Icc (0 : ℝ) T,LiftL2 period) :=
  (valueOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) u

/-- The actual pointwise comparison controls the full continuous L² path norm. -/
theorem correction_viscosity_norm {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (ν μ : ℝ) (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1)
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (R : ℝ)
    (huR : ‖u‖ ≤ R) (hvR : ‖v‖ ≤ R)
    (hu : ∀ t, u t = quadraticDuhamel period ν hν hT le_rfl (D.coefficients period hq) 0 u t)
    (hv : ∀ t, v t = quadraticDuhamel period μ hμ hT le_rfl (D.coefficients period hq) 0 v t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ t, value period (u t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hvd : ∀ t, value period (v t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ‖valuePath period T u-valuePath period T v‖ ≤ B.comparisonConstant period R*|ν-μ| := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (B.comparisonConstant_nonneg period R) (abs_nonneg _))).mpr
  exact correction_viscosity_pointwise period hq T hT D B ν μ hν hμ hν1 u v R huR hvR hu hv hz hud hvd

/-- Every actual uniformly Sobolev-bounded correction family with Cauchy viscosities is Cauchy in continuous cylinder L².
Both the nonlinear difference equation and its metric estimate are proved internally. -/
theorem correction_family_cauchy {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (hνc : CauchySeq ν)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (R : ℝ)
    (huR : ∀ n, ‖u n‖ ≤ R)
    (hu : ∀ n t, u n t = quadraticDuhamel period (ν n) (hν n) hT le_rfl (D.coefficients period hq) 0 (u n) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) :
    CauchySeq (fun n => valuePath period T (u n)) := by
  apply cauchySeq_of_norm_le _ ν (B.comparisonConstant period R) (B.comparisonConstant_nonneg period R) hνc
  intro m n
  exact correction_viscosity_norm period hq T hT D B (ν m) (ν n) (hν m) (hν n) (hν1 m)
    (u m) (u n) R (huR m) (huR n) (hu m) (hu n) hz (hud m) (hud n)

end EulerViscosityCauchy
end
end EulerChunkUnit

section EulerChunkUnit

/-! The already-proved Gevrey budgets supply every actual vanishing-viscosity stability budget. -/

noncomputable section

namespace EulerGevreyStabilityBudget

open MeasureTheory Set EulerLiftedGradientSpace EulerLiftedPressure EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerJetProductBounds EulerH6Pressure
  EulerSobolevGevreyOperators EulerPacketWeights EulerSobolevCoefficientPressure
  EulerCorrectionOperators EulerCorrectionLowerData EulerCorrectionEnergyData EulerCorrectionStabilityBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- The actual uniform coefficient bound is contained in its fixed H6 coefficient block. -/
theorem coefficient_bound_le_block {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A) :
    (A.bound : ℝ) ≤ coefficientBlock period K 6 0 := by
  have hsum : 0 ≤ ∑ r ∈ Finset.range 7, boundLevel period K r :=
    Finset.sum_nonneg (fun r _ => boundLevel_nonneg K)
  have hsingle : boundLevel period K 0 ≤ ∑ r ∈ Finset.range 7, boundLevel period K r :=
    Finset.single_le_sum (f := fun r => boundLevel period K r) (fun r _ => boundLevel_nonneg K) (by norm_num : 0 ∈ Finset.range 7)
  have hzero : boundLevel period K 0 = (A.bound : ℝ) := by cases K <;> simp only [boundLevel]
  rw [hzero] at hsingle
  unfold coefficientBlock
  norm_num only [Nat.reduceAdd,zero_add,pow_succ,pow_zero,one_mul]
  nlinarith only [hsum,hsingle]

omit [Fact (0 < period)] in
/-- The actual uniform coefficient bound is contained in every positive-radius truncated Gevrey coefficient sum. -/
theorem coefficient_bound_le_weighted {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    (A.bound : ℝ) ≤ weightedCoefficient period K 6 N ρ := by
  have hsingle : weight ρ 0*coefficientBlock period K 6 0 ≤ weightedCoefficient period K 6 N ρ :=
    Finset.single_le_sum (f := fun n => weight ρ n*coefficientBlock period K 6 n)
      (fun n _ => mul_nonneg (weight_pos hρ n).le (coefficientBlock_nonneg K))
      (by simp : 0 ∈ Finset.range (N+1))
  norm_num only [weight,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,div_one,one_mul] at hsingle
  exact (coefficient_bound_le_block period K).trans hsingle

/-- The concrete global Gevrey and metric budgets directly construct the viscosity comparison budget on the genuine lower equation. -/
def stabilityBudgetLower {q : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, EulerSpatialSobolevInverse.CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, EulerSpatialSobolevInverse.CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, EulerSpatialSobolevInverse.CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (N : ℕ) (R : C(Icc (0 : ℝ) T,ℝ)) (hq : 6 ≤ q+1)
    (B : SpatialBudget period hq D N R) (K : MetricBudget period T hT D) :
    StabilityBudget period hT (lowerData period D KG KL KQ hG hL hQ) where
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
  linear := B.A0
  quadratic := B.A2
  bound_le t := (coefficientOperator_norm_le (K.metric t).coefficient (K.metric t).measurable
    (K.metric t).bound (K.metric t).norm_bound).trans (K.bound_le t)
  first_le := K.first_le
  time_le := K.time_le
  linear_le t := (coefficient_bound_le_weighted period (D.linear.jet t) N (R t) (B.radius_pos t)).trans (B.linear t)
  quadratic_le t := (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    coefficient_bound_le_weighted period ((D.quadratic i).jet t) N (R t) (B.radius_pos t))).trans (B.quadratic t)

end EulerGevreyStabilityBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong-derivative interpolation on the actual cylinder Sobolev spaces. -/

noncomputable section

namespace EulerSobolevInterpolation

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerPressureSpatialRegularity EulerLiftedWeakDerivative
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- One genuine derivative is controlled by its parent word and one available higher derivative. -/
theorem word_square_le_parent {s n : ℕ} (h : n+2 ≤ s) (u : SobolevSpace period s)
    (w : Fin n → Fin 4) (i : Fin 4) :
    ‖word period u (by omega : n+1 ≤ s) (Fin.cons i w)‖^2 ≤
      ‖word period u (by omega : n ≤ s) w‖*‖u‖ := by
  have hp := translation_derivative_pairing period (standardDirection i)
    (word period u (by omega : n ≤ s) w)
    (word period u (by omega : n+1 ≤ s) (Fin.cons i w))
    (word period u (by omega : n+1 ≤ s) (Fin.cons i w))
    (word period u h (Fin.cons i (Fin.cons i w)))
    (word_hasDerivAt period u (by omega : n < s) w i)
    (word_hasDerivAt period u (by omega : n+1 < s) (Fin.cons i w) i)
  rw [real_inner_self_eq_norm_sq] at hp
  calc
    _ = -inner ℝ (word period u (by omega : n ≤ s) w)
        (word period u h (Fin.cons i (Fin.cons i w))) := hp
    _ ≤ |inner ℝ (word period u (by omega : n ≤ s) w)
        (word period u h (Fin.cons i (Fin.cons i w)))| := neg_le_abs _
    _ ≤ ‖word period u (by omega : n ≤ s) w‖*
        ‖word period u h (Fin.cons i (Fin.cons i w))‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (word_norm_le period u ⟨⟨n+2,Nat.lt_succ_of_le h⟩,Fin.cons i (Fin.cons i w)⟩) (norm_nonneg _)

end EulerSobolevInterpolation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual uniform-in-time interpolation and its Cauchy consequence. -/

noncomputable section

namespace EulerSobolevPathInterpolation

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevInterpolation
open scoped Topology

/-- A squared difference estimate transfers the Cauchy property without an unproved interpolation premise. -/
theorem cauchySeq_of_square_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : ℕ → E) (g : ℕ → F) (A : ℝ) (hA : 0 ≤ A) (hf : CauchySeq f)
    (h : ∀ m n, ‖g m-g n‖^2 ≤ A*‖f m-f n‖) : CauchySeq g := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hd : 0 < ε^2/(A+1) := div_pos (sq_pos_of_pos hε) (by linarith)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf (ε^2/(A+1)) hd
  refine ⟨N,fun m hm n hn => ?_⟩
  have hs := h m n
  have hp := hN m hm n hn
  rw [dist_eq_norm] at hp ⊢
  have hsmall : (A+1)*‖f m-f n‖ < ε^2 := by
    have hh := (lt_div_iff₀ (by linarith : 0 < A+1)).mp hp
    nlinarith only [hh]
  have hf0 := norm_nonneg (f m-f n)
  have hg0 := norm_nonneg (g m-g n)
  nlinarith

/-- Linear interpolation bounds transfer to differences using only the two state bounds. -/
private theorem clm_difference_square_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : V →L[ℝ] W) (h : ∀ u, ‖A u‖^2 ≤ ‖B u‖*‖u‖)
    (M : ℝ) (u v : V) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖A u-A v‖^2 ≤ 2*M*‖B u-B v‖ := by
  have hb := h (u-v)
  rw [map_sub, map_sub] at hb
  have hs : ‖u-v‖ ≤ 2*M :=
    (norm_sub_le u v).trans ((add_le_add hu hv).trans_eq (two_mul M).symm)
  exact hb.trans ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq (mul_comm _ _))

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on each actual Sobolev space. -/
local instance interpolationGroup (s : ℕ) : NormedAddCommGroup (SobolevSpace period s) := inferInstance

/-- The inherited real normed space on each actual Sobolev space. -/
local instance interpolationSpace (s : ℕ) : NormedSpace ℝ (SobolevSpace period s) := inferInstance

/-- One actual Sobolev derivative coordinate as a continuous time-path operator. -/
def wordPathOperator {s n : ℕ} (h : n ≤ s) (w : Fin n → Fin 4) (T : ℝ) :
    C(Icc (0 : ℝ) T,SobolevSpace period s) →L[ℝ] C(Icc (0 : ℝ) T,LiftL2 period) :=
  (wordOperator period ⟨⟨n,Nat.lt_succ_of_le h⟩,w⟩).compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- The derivative path is its literal derivative coordinate at each time. -/
theorem wordPathOperator_apply {s n : ℕ} (h : n ≤ s) (w : Fin n → Fin 4) (T : ℝ)
    (u : C(Icc (0 : ℝ) T,SobolevSpace period s)) (t : Icc (0 : ℝ) T) :
    wordPathOperator period h w T u t = word period (u t) h w := rfl

/-- The exact strong-derivative interpolation inequality also controls the uniform time-path norm. -/
theorem wordPath_square_bound {s n : ℕ} (h : n+2 ≤ s) (w : Fin n → Fin 4) (i : Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T,SobolevSpace period s)) :
    ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u‖^2 ≤
      ‖wordPathOperator period (by omega : n ≤ s) w T u‖*‖u‖ := by
  let A := ‖wordPathOperator period (by omega : n ≤ s) w T u‖*‖u‖
  have hA : 0 ≤ A := mul_nonneg
    (norm_nonneg (wordPathOperator period (by omega : n ≤ s) w T u)) (norm_nonneg u)
  have hb : ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u‖ ≤ Real.sqrt A := by
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg A)).mpr
    intro t
    apply Real.le_sqrt_of_sq_le
    exact (word_square_le_parent period h (u t) w i).trans
      (mul_le_mul ((wordPathOperator period (by omega : n ≤ s) w T u).norm_coe_le_norm t)
        (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg A)).mpr hb
  rw [Real.sq_sqrt hA] at hs
  exact hs

/-- Actual derivative-coordinate paths preserve subtraction. -/
theorem wordPath_sub {s n : ℕ} (h : n ≤ s) (w : Fin n → Fin 4) (T : ℝ)
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period s)) :
    wordPathOperator period h w T (u-v) = wordPathOperator period h w T u-wordPathOperator period h w T v := by
  ext t
  rfl

/-- The actual difference interpolation estimate depends only on the two given uniform state bounds. -/
theorem wordPath_difference_square_bound {s n : ℕ} (h : n+2 ≤ s) (w : Fin n → Fin 4) (i : Fin 4)
    (T M : ℝ) (u v : C(Icc (0 : ℝ) T,SobolevSpace period s)) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T u-
      wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T v‖^2 ≤
      2*M*‖wordPathOperator period (by omega : n ≤ s) w T u-wordPathOperator period (by omega : n ≤ s) w T v‖ := by
  exact clm_difference_square_bound
    (V := C(Icc (0 : ℝ) T,SobolevSpace period s))
    (W := C(Icc (0 : ℝ) T,LiftL2 period))
    (wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T)
    (wordPathOperator period (by omega : n ≤ s) w T)
    (wordPath_square_bound period h w i T) M u v hu hv

/-- Uniformly bounded actual Sobolev paths transfer Cauchy control from a parent word to a derivative. -/
theorem wordPath_cauchy_step {s n : ℕ} (h : n+2 ≤ s) (w : Fin n → Fin 4) (i : Fin 4)
    (T M : ℝ) (hM : 0 ≤ M) (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s))
    (hu : ∀ k, ‖u k‖ ≤ M)
    (hw : CauchySeq (fun k => wordPathOperator period (by omega : n ≤ s) w T (u k))) :
    CauchySeq (fun k => wordPathOperator period (by omega : n+1 ≤ s) (Fin.cons i w) T (u k)) :=
  cauchySeq_of_square_bound _ _ (2*M) (by positivity) hw
    (fun k l => wordPath_difference_square_bound period h w i T M (u k) (u l) (hu k) (hu l))

end EulerSobolevPathInterpolation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform Sobolev bounds and actual L² convergence give strong convergence below the top derivative order. -/

noncomputable section

namespace EulerSobolevCauchyInterpolation

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevPathInterpolation
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on the actual Sobolev state space. -/
local instance cauchySobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- The inherited real normed space on the actual Sobolev state space. -/
local instance cauchySobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Every actual derivative coordinate below the top uniformly bounded order is a Cauchy path. -/
theorem wordPath_cauchy_of_value {s : ℕ} (T M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 : CauchySeq (fun k => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    ∀ (n : ℕ) (hn : n < s) (w : Fin n → Fin 4),
      CauchySeq (fun k => wordPathOperator period hn.le w T (u k)) := by
  intro n
  induction n with
  | zero =>
    intro hn w
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    exact h0
  | succ n ih =>
    intro hn w
    have h := wordPath_cauchy_step period (by omega : n+2 ≤ s) (Fin.tail w) (w 0) T M hM u hu
      (ih (by omega) (Fin.tail w))
    simpa only [Fin.cons_self_tail] using h

/-- The complete Sobolev time path expressed by its finitely many literal coordinate paths. -/
def pathCoordinates (q : ℕ) (T : ℝ) :
    C(Icc (0 : ℝ) T,SobolevSpace period q) →L[ℝ]
      (SobolevWord q → C(Icc (0 : ℝ) T,LiftL2 period)) :=
  ContinuousLinearMap.pi (fun w => wordPathOperator period (Nat.le_of_lt_succ w.1.isLt) w.2 T)

/-- The actual finite-coordinate path map preserves the full uniform Sobolev norm exactly. -/
theorem pathCoordinates_norm (q : ℕ) (T : ℝ) (u : C(Icc (0 : ℝ) T,SobolevSpace period q)) :
    ‖pathCoordinates period q T u‖ = ‖u‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
    intro w
    apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
    intro t
    exact (word_norm_le period (u t) w).trans (u.norm_coe_le_norm t)
  · apply (ContinuousMap.norm_le u (norm_nonneg (pathCoordinates period q T u))).mpr
    intro t
    change ‖(u t).val‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (pathCoordinates period q T u))).mpr
    intro w
    exact ((pathCoordinates period q T u w).norm_coe_le_norm t).trans
      (norm_le_pi_norm (pathCoordinates period q T u) w)

/-- Cauchy control of every actual coordinate path gives Cauchy control in the complete Sobolev path space. -/
theorem path_cauchy_of_coordinates (q : ℕ) (T : ℝ)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q))
    (hu : ∀ w : SobolevWord q, CauchySeq (fun k => pathCoordinates period q T (u k) w)) : CauchySeq u := by
  have hi : Isometry (pathCoordinates period q T) :=
    AddMonoidHomClass.isometry_of_norm _ (pathCoordinates_norm period q T)
  have hc : CauchySeq (fun k => pathCoordinates period q T (u k)) := by
    unfold CauchySeq
    apply (cauchy_pi_iff' (fun _ : SobolevWord q => C(Icc (0 : ℝ) T,LiftL2 period))).mpr
    intro w
    simpa only [CauchySeq,Filter.map_map,Function.comp_def] using hu w
  have h := hi.isUniformInducing.cauchy_map_iff (F := Filter.map u Filter.atTop)
  apply h.mp
  simpa only [CauchySeq,Filter.map_map,Function.comp_def] using hc

/-- A uniformly bounded actual Sobolev sequence that is Cauchy in L² is Cauchy at every strictly lower Sobolev order, uniformly in time. -/
theorem cauchy_restrict_of_value {s q : ℕ} (hq : q < s) (T M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 : CauchySeq (fun k => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    CauchySeq (fun k => (restrictOperator period hq.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k)) := by
  apply path_cauchy_of_coordinates period q T
  intro w
  exact wordPath_cauchy_of_value period T M hM u hu h0 w.1.val
    ((Nat.le_of_lt_succ w.1.isLt).trans_lt hq) w.2

/-- Completeness produces the actual strong lower-order Sobolev limit from those concrete bounds. -/
theorem exists_limit_restrict_of_value {s q : ℕ} (hq : q < s) (T M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) (hu : ∀ k, ‖u k‖ ≤ M)
    (h0 : CauchySeq (fun k => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))) :
    ∃ v : C(Icc (0 : ℝ) T,SobolevSpace period q),
      Filter.Tendsto (fun k => (restrictOperator period hq.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u k))
        Filter.atTop (𝓝 v) :=
  cauchySeq_tendsto_of_complete (cauchy_restrict_of_value period hq T M hM u hu h0)

end EulerSobolevCauchyInterpolation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine norm, trace, and divergence constraints persist under actual uniform Sobolev limits. -/

noncomputable section

namespace EulerSobolevPathLimits

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerViscosityCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on the actual Sobolev path values. -/
local instance pathLimitGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- The inherited real normed space on the actual Sobolev path values. -/
local instance pathLimitSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual Sobolev restriction is contractive for the uniform time-path norm. -/
theorem restrict_path_norm {s q : ℕ} (hq : q ≤ s) (T : ℝ)
    (u : C(Icc (0 : ℝ) T,SobolevSpace period s)) :
    ‖(restrictOperator period hq).compLeftContinuous ℝ (Icc (0 : ℝ) T) u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  exact (restrictOperator_bound period hq (u t)).trans (u.norm_coe_le_norm t)

/-- Uniform state bounds persist at the actual strong Sobolev limit. -/
theorem limit_norm_bound {q : ℕ} (T R : ℝ)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q)) (v : C(Icc (0 : ℝ) T,SobolevSpace period q))
    (h : Filter.Tendsto u Filter.atTop (𝓝 v)) (hu : ∀ n, ‖u n‖ ≤ R) : ‖v‖ ≤ R := by
  have hh : Filter.Tendsto (fun n => ‖u n‖) Filter.atTop (𝓝 ‖v‖) :=
    (continuous_norm.tendsto v).comp h
  exact le_of_tendsto hh (Filter.Eventually.of_forall hu)

/-- A fixed zero trace is preserved by actual uniform Sobolev convergence. -/
theorem limit_zero_trace {q : ℕ} (T : ℝ) (t : Icc (0 : ℝ) T)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q)) (v : C(Icc (0 : ℝ) T,SobolevSpace period q))
    (h : Filter.Tendsto u Filter.atTop (𝓝 v)) (hu : ∀ n, u n t = 0) : v t = 0 := by
  have hv := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp h
  have hz : Filter.Tendsto (fun n => u n t) Filter.atTop (𝓝 (0 : SobolevSpace period q)) :=
    tendsto_const_nhds.congr (fun n => (hu n).symm)
  exact tendsto_nhds_unique hv hz

/-- The genuine lifted divergence constraint is closed under actual uniform Sobolev convergence. -/
theorem limit_divergenceFree {q : ℕ} (T : ℝ) (κ : ℝ) (m : Vector3)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q)) (v : C(Icc (0 : ℝ) T,SobolevSpace period q))
    (h : Filter.Tendsto u Filter.atTop (𝓝 v))
    (hu : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period κ m) (t : Icc (0 : ℝ) T) :
    value period (v t) ∈ divergenceFreeSpace period κ m := by
  have hv := (valueOperator period q).continuous.tendsto (v t) |>.comp
    (((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp h)
  exact (Submodule.isClosed_orthogonal (gradientSpace period κ m)).mem_of_tendsto hv
    (Filter.Eventually.of_forall (fun n => hu n t))

end EulerSobolevPathLimits
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong lower-Sobolev compactness of an actual uniformly bounded correction family. -/

noncomputable section

namespace EulerCorrectionFamilyCompactness

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerQuadraticSource EulerCorrectionStabilityBudget EulerViscosityCauchy
  EulerSobolevCauchyInterpolation EulerSobolevPathLimits
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev normed-group instance for family compactness. -/
local instance familySobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance for family compactness. -/
local instance familySobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual one-order restriction equals the original truncation map. -/
theorem restrict_eq_truncate (q : ℕ) : restrictOperator period (Nat.le_succ q)=truncateOperator period q := by
  apply ContinuousLinearMap.ext
  intro f
  apply value_injective period
  rfl

/-- Actual strong lower-order Sobolev compactness retains the trace, divergence constraint and common norm bound. -/
theorem exists_limit_with_constraints {s q : ℕ} (hqs : q < s) (T : ℝ) (hT : 0 ≤ T)
    (κ : ℝ) (m : Vector3) (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period s)) (M : ℝ)
    (huM : ∀ n, ‖u n‖ ≤ M) (hu0 : ∀ n, u n ⟨0,le_rfl,hT⟩=0)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period κ m)
    (hCauchy : CauchySeq (fun n => (valueOperator period s).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))) :
    ∃ e : C(Icc (0 : ℝ) T,SobolevSpace period q),
      Filter.Tendsto (fun n => (restrictOperator period hqs.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
        Filter.atTop (𝓝 e) ∧
      e ⟨0,le_rfl,hT⟩=0 ∧ (∀ t, value period (e t) ∈ divergenceFreeSpace period κ m) ∧ ‖e‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (huM 0)
  obtain ⟨e,hlimit⟩ := exists_limit_restrict_of_value period hqs T M hM u huM hCauchy
  let ul := fun n => (restrictOperator period hqs.le).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n)
  have hul (n : ℕ) : ‖ul n‖ ≤ M := (restrict_path_norm period hqs.le T (u n)).trans (huM n)
  have hi : e ⟨0,le_rfl,hT⟩=0 := limit_zero_trace period T ⟨0,le_rfl,hT⟩ ul e hlimit (fun n => by
    change restrictOperator period hqs.le (u n ⟨0,le_rfl,hT⟩)=0
    rw [hu0 n,map_zero])
  have hd : ∀ t, value period (e t) ∈ divergenceFreeSpace period κ m :=
    limit_divergenceFree period T κ m ul e hlimit hud
  exact ⟨e,hlimit,hi,hd,limit_norm_bound period T M ul e hlimit hul⟩

/-- Genuine uniformly bounded correction solutions with Cauchy viscosities have an actual strong lower-Sobolev limit with the original trace and divergence constraint. -/
theorem exists_correction_family_limit {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period q (Icc (0 : ℝ) T)) (B : StabilityBudget period hT D)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (hνc : CauchySeq ν)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (M : ℝ) (huM : ∀ n, ‖u n‖ ≤ M)
    (hu0 : ∀ n, u n ⟨0,le_rfl,hT⟩=0)
    (hu : ∀ n t, u n t = quadraticDuhamel period (ν n) (hν n) hT le_rfl (D.coefficients period hq) 0 (u n) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : C(Icc (0 : ℝ) T,SobolevSpace period q),
      Filter.Tendsto (fun n => (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
        Filter.atTop (𝓝 e) ∧
      e ⟨0,le_rfl,hT⟩=0 ∧ (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧ ‖e‖ ≤ M := by
  have hCauchy := correction_family_cauchy period hq T hT D B ν hν hν1 hνc u M huM hu hz hud
  have h := exists_limit_with_constraints period (Nat.lt_succ_self q) T hT D.κ D.direction u M huM hu0 hud hCauchy
  simpa only [restrict_eq_truncate period q] using h

end EulerCorrectionFamilyCompactness
end
end EulerChunkUnit

section EulerChunkUnit

/-! Applying the concrete Gevrey budgets to a genuinely bounded viscous correction family. -/

noncomputable section

namespace EulerGevreyFamilyCompactness

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerQuadraticSource EulerGevreyStabilityBudget EulerCorrectionFamilyCompactness
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Concrete Gevrey and inverse-metric budgets turn a genuinely bounded correction family into its actual strong lower-order limit. -/
theorem exists_limit_of_gevrey_family {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (N : ℕ) (R : C(Icc (0 : ℝ) T,ℝ))
    (B : SpatialBudget period (by omega : 6 ≤ q+1) D N R) (K : MetricBudget period T hT D)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1) (hνc : CauchySeq ν)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period (q+1))) (M : ℝ)
    (huM : ∀ n, ‖u n‖ ≤ M) (hu0 : ∀ n, u n ⟨0,le_rfl,hT⟩=0)
    (hu : ∀ n t, u n t = quadraticDuhamel period (ν n) (hν n) hT le_rfl
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (u n) t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ e : C(Icc (0 : ℝ) T,SobolevSpace period q),
      Filter.Tendsto (fun n => (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
        Filter.atTop (𝓝 e) ∧
      e ⟨0,le_rfl,hT⟩=0 ∧ (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧ ‖e‖ ≤ M := by
  let Dlow := lowerData period D KG KL KQ hGq hLq hQq
  let Bstable := stabilityBudgetLower period hT D KG KL KQ hGq hLq hQq N R (by omega) B K
  have hcz : ∀ t, value period (Dlow.approximation t) ∈ divergenceFreeSpace period Dlow.κ Dlow.direction := by
    intro t
    exact hz t
  exact exists_correction_family_limit period hq T hT Dlow Bstable ν hν hν1 hνc u M huM hu0 hu hcz hud

end EulerGevreyFamilyCompactness
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual finite Gevrey metric energy passes to strong Sobolev limits. -/

noncomputable section

namespace EulerGevreyEnergyLimit

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGevreyMetricComparison
  EulerGevreyDifferentiatedEquation EulerGevreyMetricEstimate EulerGevreyRestriction
  EulerMetricPathConvergence EulerWeightedCylinderEnergy EulerFiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual energy coordinates depend continuously on the Sobolev field. -/
theorem energyValues_continuous {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) :
    Continuous (energyValues period q N hN) := by
  apply continuous_pi
  intro I
  apply continuous_pi
  intro a
  exact (energyWordOperator period q N hN I a).continuous.congr
    (fun u => energyWordOperator_apply period q N hN I a u)

/-- The actual finite Gevrey metric energy is continuous in its Sobolev field, including zero energy. -/
theorem energyNorm_continuous {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) :
    Continuous (energyNorm period N hN ρ K) := by
  unfold energyNorm weightedMetricSum
  apply continuous_finsetSum
  intro I _
  apply Continuous.const_mul
  exact familyMetricNorm_continuous.comp
    (continuous_const.prodMk ((continuous_apply I).comp (energyValues_continuous period 6 N hN)))

/-- Restriction preserving the derivative cutoff leaves the actual Gevrey energy unchanged. -/
theorem energyNorm_restrict {p q : ℕ} (hqp : q ≤ p) (N : ℕ) (hN : N+6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period p) :
    energyNorm period N hN ρ K (restrictOperator period hqp u) =
      energyNorm period N (hN.trans hqp) ρ K u := by
  unfold energyNorm
  rw [energyValues_restrict]

/-- A genuine strong lower-order limit retains every finite metric-energy bound whose derivative cutoff is retained. -/
theorem energyNorm_limit_bound {p q : ℕ} (hqp : q ≤ p) (N : ℕ) (hN : N+6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : ℕ → SobolevSpace period p) (e : SobolevSpace period q)
    (h : Filter.Tendsto (fun n => restrictOperator period hqp (u n)) Filter.atTop (𝓝 e))
    (M : ℝ) (hb : ∀ n, energyNorm period N (hN.trans hqp) ρ K (u n) ≤ M) :
    energyNorm period N hN ρ K e ≤ M := by
  apply le_of_tendsto ((energyNorm_continuous period N hN ρ K).continuousAt.tendsto.comp h)
  exact Filter.Eventually.of_forall (fun n => by
    change energyNorm period N hN ρ K (restrictOperator period hqp (u n)) ≤ M
    rw [energyNorm_restrict]
    exact hb n)

end EulerGevreyEnergyLimit
end
end EulerChunkUnit

section EulerChunkUnit


/-! Monotonicity of the actual finite Gevrey metric energy in the external cutoff. -/

noncomputable section

namespace EulerGevreyEnergyCutoff

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGevreyMetricComparison
  EulerGevreyMetricEstimate EulerGevreyEnergyLimit EulerEnergyWordCoordinates
  EulerWeightedCylinderEnergy EulerFiniteMetricEnergy EulerPacketWeights EulerBaseWordMetric

/-- The literal inclusion of external words into a larger cutoff. -/
def externalWordInclusion {N M : ℕ} (hNM : N ≤ M) (I : ExternalWord N) : ExternalWord M :=
  ⟨Fin.castLE (Nat.succ_le_succ hNM) I.1,I.2⟩

/-- Increasing the cutoff does not identify distinct derivative words. -/
theorem externalWordInclusion_injective {N M : ℕ} (hNM : N ≤ M) :
    Function.Injective (externalWordInclusion hNM) := by
  intro I J h
  obtain ⟨i,w⟩ := I
  obtain ⟨j,v⟩ := J
  have h1 := congrArg Sigma.fst h
  have hij : i=j := Fin.castLE_injective (Nat.succ_le_succ hNM) h1
  subst j
  have hw : w=v := by
    have hh := (Sigma.mk.inj h).2
    exact eq_of_heq hh
  subst v
  rfl

variable (period : ℝ) [Fact (0 < period)]

/-- The retained energy coordinates are identical in a larger cutoff. -/
theorem energyValues_inclusion {s N M q : ℕ} (hNM : N ≤ M) (hM : M+q ≤ s)
    (u : SobolevSpace period s) (I : ExternalWord N) :
    energyValues period q M hM u (externalWordInclusion hNM I) =
      energyValues period q N (by omega) u I := by
  funext a
  rw [energyValues_eq_word,energyValues_eq_word]
  rfl

/-- The literal finite Gevrey metric energy increases with its external derivative cutoff. -/
theorem energyNorm_cutoff_mono {s N M : ℕ} (hNM : N ≤ M) (hM : M+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) :
    energyNorm period N (by omega) ρ K u ≤ energyNorm period M hM ρ K u := by
  unfold energyNorm weightedMetricSum
  apply Finset.sum_le_sum_of_injOn (externalWordInclusion hNM)
    (externalWordInclusion_injective hNM).injOn (Finset.subset_univ _)
  · intro I _
    rw [energyValues_inclusion]
    exact le_refl _
  · intro I _ _
    exact mul_nonneg (weight_pos hρ I.1.val).le (Real.sqrt_nonneg _)

end EulerGevreyEnergyCutoff
end
end EulerChunkUnit

section EulerChunkUnit

/-! Quantitative finite Gevrey bounds survive the actual strong time-path limit. -/

noncomputable section

namespace EulerGevreyEnergyPathLimit

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGevreyMetricEstimate
  EulerGevreyEnergyLimit EulerGevreyEnergyCutoff
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every retained Gevrey cutoff of the actual strong path limit keeps the genuine uniform approximation bound. -/
theorem energyNorm_path_limit_bound {p q N : ℕ} (hqp : q ≤ p) (hN : N+6 ≤ p) (T : ℝ)
    (ρ : Icc (0 : ℝ) T → ℝ) (hρ : ∀ t, 0 < ρ t)
    (K : Icc (0 : ℝ) T → LiftL2 period →L[ℝ] LiftL2 period)
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period p))
    (e : C(Icc (0 : ℝ) T,SobolevSpace period q))
    (hconv : Filter.Tendsto (fun n => (restrictOperator period hqp).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      Filter.atTop (𝓝 e))
    (B : Icc (0 : ℝ) T → ℝ)
    (hb : ∀ n t, energyNorm period N hN (ρ t) (K t) (u n t) ≤ B t)
    (P : ℕ) (hPN : P ≤ N) (hP : P+6 ≤ q) :
    ∀ t, energyNorm period P hP (ρ t) (K t) (e t) ≤ B t := by
  intro t
  have ht := (ContinuousMap.evalCLM ℝ t).continuous.tendsto e |>.comp hconv
  apply energyNorm_limit_bound period hqp P hP (ρ t) (K t) (fun n => u n t) (e t) ht (B t)
  intro n
  exact (energyNorm_cutoff_mono period hPN hN (ρ t) (hρ t) (K t) (u n t)).trans (hb n t)

end EulerGevreyEnergyPathLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual strong inviscid compactness retaining the quantitative Gevrey metric energies. -/

noncomputable section

namespace EulerGevreyInviscidEnergyCompactness

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyData EulerCorrectionEnergyMajorants EulerGevreyMetricEstimate
  EulerQuadraticSource EulerPacketWeights EulerViscosityDefect EulerViscousCorrectionFamily
  EulerGevreyStabilityBudget EulerViscosityCauchy EulerSobolevCauchyInterpolation EulerSobolevPathLimits EulerCorrectionFamilyCompactness EulerGevreyFamilyCompactness EulerGevreyEnergyPathLimit
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited Sobolev normed-group instance for compactness. -/
local instance energyCompactnessSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
/-- The inherited real Sobolev module instance for compactness. -/
local instance energyCompactnessSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual Gevrey correction construction produces its strong inviscid limit with both quantitative energy bounds at every retained cutoff.
No convergence, compactness, energy inequality, or comparison estimate is supplied as a hypothesis. -/
theorem exists_gevrey_inviscid_energy_limit {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) S))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t => (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N+6 ≤ q+1) (hNfull : q+1 ≤ N+6) (R : C(Icc (0 : ℝ) S,ℝ))
    (B : SpatialBudget period (hq.trans (Nat.le_succ q)) D N R) (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hρ0 : 0 < ρ0)
    (hdecay : 2*C*(B.B0+Δ)*S ≤ ρ0/2) (hscale : ρ0*B.Rc ≤ 1)
    (hsmall : 2*B.residual*Real.exp (3*C*S) ≤ Δ/2)
    (hR : ∀ t, R t = ρ0-2*C*(B.B0+Δ)*t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∃ u : ℕ → C(Icc (0 : ℝ) S,SobolevSpace period (q+1)),
      ∃ e : C(Icc (0 : ℝ) S,SobolevSpace period q),
        (∀ n, u n ⟨0,le_rfl,hS.le⟩ = 0 ∧
          (∀ t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
          (∀ t, u n t = quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
            ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (u n) t) ∧
          ‖u n‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N) ∧
        Filter.Tendsto (fun n => (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) S) (u n))
          Filter.atTop (𝓝 e) ∧
        e ⟨0,le_rfl,hS.le⟩ = 0 ∧
        (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        ‖e‖ ≤ metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N ∧
        ∀ (P : ℕ) (_ : P ≤ N) (hP : P+6 ≤ q) t,
          energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤
            2*B.residual*Real.exp (3*C*t.val) ∧
          energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤ Δ/2 := by
  obtain ⟨u,hu,hdefect⟩ := exists_viscous_correction_family period (q := q) hq S hS D KG KL KQ hGq hLq hQq hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR hz
  refine ⟨u,?_⟩
  let M := metricAmplification K.c*(Δ/2)/weight (min (ρ0/2) 1) N
  have huM (n : ℕ) : ‖u n‖ ≤ M := (hu n).2.2.2.2
  have hiFamily : ∀ n, u n ⟨0,le_rfl,hS.le⟩ = 0 := fun n => (hu n).1
  have hdFamily : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period D.κ D.direction :=
    fun n => (hu n).2.1
  have hmFamily : ∀ n t, u n t = quadraticDuhamel period (viscositySequence n) (viscositySequence_pos n) hS.le le_rfl
      ((lowerData period D KG KL KQ hGq hLq hQq).coefficients period hq) 0 (u n) t :=
    fun n => (hu n).2.2.1
  have heFamily : ∀ n t, energyNorm period N hN (R t) (K.operatorPath period t) (u n t)
      ≤ 2*B.residual*Real.exp (3*C*t.val) ∧
      energyNorm period N hN (R t) (K.operatorPath period t) (u n t) ≤ Δ/2 :=
    fun n => (hu n).2.2.2.1
  clear hu hdefect hG hNfull hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR
  have hvc : CauchySeq viscositySequence := viscositySequence_tendsto.cauchySeq
  have hlim := exists_limit_of_gevrey_family period (q := q) hq S hS.le D KG KL KQ hGq hLq hQq N R B K
    viscositySequence viscositySequence_pos viscositySequence_le_one hvc
  apply Exists.imp (fun e he => ?_) (hlim u M huM hiFamily hmFamily hz hdFamily)
  refine ⟨(fun n => ⟨hiFamily n,hdFamily n,hmFamily n,huM n⟩),
    he.1,he.2.1,he.2.2.1,he.2.2.2,?_⟩
  intro P hPN hP t
  have hconv : Filter.Tendsto (fun n =>
      (restrictOperator period (Nat.le_succ q)).compLeftContinuous ℝ (Icc (0 : ℝ) S) (u n))
      Filter.atTop (𝓝 e) := by
    simpa only [restrict_eq_truncate] using he.1
  exact ⟨energyNorm_path_limit_bound period (Nat.le_succ q) hN S R B.radius_pos
      (K.operatorPath period) u e hconv (fun τ => 2*B.residual*Real.exp (3*C*τ.val))
      (fun n τ => (heFamily n τ).1) P hPN hP t,
    energyNorm_path_limit_bound period (Nat.le_succ q) hN S R B.radius_pos
      (K.operatorPath period) u e hconv (fun _ => Δ/2)
      (fun n τ => (heFamily n τ).2) P hPN hP t⟩

end EulerGevreyInviscidEnergyCompactness
end
end EulerChunkUnit


