-- Prove2me | Definitions.hex_66.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationFunction
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationFunction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T06:38:00.099224+00:00
-- url     : https://prove2.me/theorems/6635b012-3e27-5e27-b281-5cf18e73c0b3
-- title:
--   Multiplication Function
-- statement:
--   Definitions and structural lemmas for Multiplication Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MultiplicationFunction.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.MultiplicationFunction.mulFn.{u_1} :
    {X : Type u_1} →
      [inst : MeasurableSpace X] →
        {ν : MeasureTheory.Measure X} →
          (c : X → ℝ) →
            Measurable c →
              (∀ (x : X), |c x| ≤ (1 : ℝ)) → ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν) → ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν) :=
  fun {X} _ {ν} c hc hb f =>
    MeasureTheory.MemLp.toLp (fun x : X => (c x : ℂ) * f x)
      (MeasureTheory.MemLp.of_le (MeasureTheory.Lp.memLp f)
        ((Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul
          (MeasureTheory.Lp.aestronglyMeasurable f))
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hb x)) :
        MeasureTheory.MemLp (fun x : X => (c x : ℂ) * f x) 2 ν)


