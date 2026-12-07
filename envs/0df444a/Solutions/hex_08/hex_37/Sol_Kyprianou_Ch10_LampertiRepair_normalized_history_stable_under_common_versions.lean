-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.normalized_history_stable_under_common_versions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:52:31.916662+00:00
-- url     : https://prove2.me/submissions/11a14749-4273-456f-8331-a13871211602

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Process.Filtration

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (U : Mass → Ω → Mass) (V : Time → Ω → Mass) (L L' : Ω → Mass)
    (hVers : ∀ᵐ w ∂P, (∀ t : Time, V t w = U t w) ∧ L' w = L w)
    (T : Mechanism.Parameters)
    (hOrig : ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[F a] A →
      let S (v : Time) (w : Ω) :=
        (expNegMass q (U v w)).toReal - Mechanism.psi T q *
          ∫ u in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
            (expNegMass q (U (ENNReal.ofReal u) w)).toReal
      (∫ w in A, S a w ∂P) = ∫ w in A, S b w ∂P) :
    ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[F a] A →
      let S (v : Time) (w : Ω) :=
        (expNegMass q (V v w)).toReal - Mechanism.psi T q *
          ∫ u in (0:ℝ)..(min (v : Mass) (L' w)).toReal,
            (expNegMass q (V (Real.toNNReal u) w)).toReal
      (∫ w in A, S b w ∂P) = ∫ w in A, S a w ∂P := by
  intro q hq a b hab A hA
  let S (v : Time) (w : Ω) :=
    (expNegMass q (V v w)).toReal - Mechanism.psi T q *
      ∫ u in (0:ℝ)..(min (v : Mass) (L' w)).toReal,
        (expNegMass q (V (Real.toNNReal u) w)).toReal
  let R (v : Time) (w : Ω) :=
    (expNegMass q (U v w)).toReal - Mechanism.psi T q *
      ∫ u in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
        (expNegMass q (U (ENNReal.ofReal u) w)).toReal
  have e (v : Time) : S v =ᵐ[P.restrict A] R v := by
    filter_upwards [ae_restrict_of_ae hVers] with w hw
    change S v w = R v w
    dsimp only [S,R]
    rw [hw.2,hw.1 v]
    simp only [intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    congr 2
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
      change (expNegMass q (V (Real.toNNReal u) w)).toReal = (expNegMass q (U (ENNReal.ofReal u) w)).toReal
      exact congrArg (fun z => (expNegMass q z).toReal) (hw.1 _))
  change (∫ w in A, S b w ∂P) = ∫ w in A, S a w ∂P
  rw [integral_congr_ae (e b), integral_congr_ae (e a)]
  exact (hOrig q hq a b hab A hA).symm
