-- Prove2me | Definitions.hex_50.hex_f9.Def_V7_StrictModel
-- name    : V7_StrictModel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:53:47.460139+00:00
-- url     : https://prove2.me/theorems/50f918e2-24bd-42af-8ec9-049d316b3a90
-- title:
--   Strict Model
-- statement:
--   Definitions and structural lemmas for Strict Model, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/StrictModel.lean

import Definitions.hex_9e.hex_04.Def_V7_Foundation
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
set_option autoImplicit true
open MeasureTheory
namespace V7
abbrev StrictPoint := Point 1
abbrev StrictObservation := Observation 1
abbrev StrictTranscript := List StrictObservation
instance : MeasurableSpace StrictObservation :=
  MeasurableSpace.comap
    (fun obs => (obs.point, obs.value, obs.gradient)) inferInstance
@[instance_reducible] def strictTranscriptMeasurableSpace :
    MeasurableSpace StrictTranscript :=
  MeasurableSpace.generateFrom {s : Set StrictTranscript |
    (∃ n : ℕ, s = {trace | trace.length = n}) ∨
    ∃ (k : ℕ) (B : Set StrictObservation), MeasurableSet B ∧
      s = {trace | ∃ obs ∈ B, (trace.drop k).head? = some obs}}
instance : MeasurableSpace StrictTranscript := strictTranscriptMeasurableSpace
structure StrictLocalMethod where
  eps : ℝ
  x0 : StrictPoint
  nextQuery : StrictTranscript → StrictPoint
  output : ℕ → StrictTranscript → StrictPoint
  nextQuery_measurable : Measurable nextQuery
  output_measurable : ∀ N, Measurable (output N)
structure RandomizedStrictLocalMethod (Ω : Type*) [MeasurableSpace Ω] where
  run : Ω → StrictLocalMethod
  joint_nextQuery_measurable : Measurable
    (fun z : Ω × StrictTranscript => (run z.1).nextQuery z.2)
  joint_output_measurable : ∀ N, Measurable
    (fun z : Ω × StrictTranscript => (run z.1).output N z.2)
instance [MeasurableSpace Ω] : CoeFun (RandomizedStrictLocalMethod Ω)
    (fun _ => Ω → StrictLocalMethod) := ⟨RandomizedStrictLocalMethod.run⟩
def StrictTranscriptExact (oracle : PairOracle 1) (trace : StrictTranscript) : Prop :=
  TraceExact oracle trace
def StrictAllFirstNQueriesFail (eps : ℝ) (oracle : PairOracle 1)
    (trace : StrictTranscript) (N : ℕ) : Prop :=
  trace.length = N ∧
  ∀ obs ∈ trace, eps < |oracle.gradient obs.point 0|
def StrictFiniteOutputFails (method : StrictLocalMethod) (oracle : PairOracle 1)
    (trace : StrictTranscript) (N : ℕ) : Prop :=
  method.eps < |oracle.gradient (method.output N trace) 0|
def StrictSuccessThrough (method : StrictLocalMethod) (oracle : PairOracle 1)
    (trace : StrictTranscript) (N : ℕ) : Prop :=
  (∃ obs ∈ trace.take N, |oracle.gradient obs.point 0| ≤ method.eps) ∨
  |oracle.gradient (method.output N trace) 0| ≤ method.eps
def ExactGradientLipschitzConstant (oracle : PairOracle 1) (L : ℝ) : Prop :=
  (∀ x y, |oracle.gradient x 0 - oracle.gradient y 0| ≤ L * |x 0 - y 0|) ∧
  ∀ L' : ℝ,
    (∀ x y, |oracle.gradient x 0 - oracle.gradient y 0| ≤ L' * |x 0 - y 0|) →
    L ≤ L'
def IsCoerciveReal (f : StrictPoint → ℝ) : Prop :=
  ∀ B : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R ≤ |x 0| → B ≤ f x
def UniqueMinimizer (f : StrictPoint → ℝ) (xstar : StrictPoint) : Prop :=
  (∀ x, f xstar ≤ f x) ∧ ∀ x, f x = f xstar → x = xstar
noncomputable def strictHardFamily (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) : ℝ :=
  let g := 2 * eps
  let z := x 0 - x0 0
  if z ≤ H then -g * z
  else if z ≤ 3 * H then -g * z + (g / (2 * H)) * (z - H) ^ 2
  else g * z - 4 * g * H
noncomputable def strictHardDerivative (eps : ℝ) (x0 : StrictPoint) (H : ℝ)
    (x : StrictPoint) : StrictPoint :=
  fun _ =>
    let g := 2 * eps
    let z := x 0 - x0 0
    if z ≤ H then -g else if z ≤ 3 * H then g * (z / H - 2) else g
def StrictHardInstance (eps : ℝ) (x0 : StrictPoint) (H L R : ℝ)
    (oracle : PairOracle 1) (xstar : StrictPoint) : Prop :=
  0 < H ∧
  oracle.value = strictHardFamily eps x0 H ∧
  oracle.gradient = strictHardDerivative eps x0 H ∧
  O3.IsConvexObjective oracle.value ∧
  IsCoerciveReal oracle.value ∧
  O3.IsCoordinateGradient oracle.value oracle.gradient ∧
  UniqueMinimizer oracle.value xstar ∧
  ExactGradientLipschitzConstant oracle L ∧
  0 < L ∧ R = |xstar 0 - x0 0| ∧ L * R / eps = 4
noncomputable def strictAffineOracle (eps : ℝ) (x0 : StrictPoint) : PairOracle 1 :=
  { value := fun x => -(2 * eps) * (x 0 - x0 0)
    gradient := fun _ _ => -(2 * eps) }
def StrictNormalizedInstance (eps : ℝ) (x0 : StrictPoint) (L R : ℝ)
    (oracle : PairOracle 1) (xstar : StrictPoint) : Prop :=
  O3.IsConvexObjective oracle.value ∧ IsCoerciveReal oracle.value ∧
  O3.IsCoordinateGradient oracle.value oracle.gradient ∧
  UniqueMinimizer oracle.value xstar ∧
  ExactGradientLipschitzConstant oracle L ∧
  0 < L ∧ R = |xstar 0 - x0 0| ∧ L * R / eps = 4
noncomputable def strictHittingTime (method : StrictLocalMethod)
    (oracle : PairOracle 1) (traces : ℕ → StrictTranscript) : ENNReal :=
  sInf {t : ENNReal | ∃ N : ℕ, t = (N : ENNReal) ∧
    StrictSuccessThrough method oracle (traces N) N}
def StrictRunConsistent (method : StrictLocalMethod) (oracle : PairOracle 1)
    (trace : StrictTranscript) : Prop :=
  StrictTranscriptExact oracle trace ∧
  ∀ (t : ℕ) (ht : t < trace.length),
    (trace.get ⟨t, ht⟩).point =
      if t = 0 then method.x0 else method.nextQuery (trace.take t)
end V7


