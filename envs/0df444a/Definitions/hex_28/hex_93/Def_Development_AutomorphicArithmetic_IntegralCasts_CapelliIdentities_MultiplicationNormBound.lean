-- Prove2me | Definitions.hex_28.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationNormBound
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationNormBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T06:38:03.556519+00:00
-- url     : https://prove2.me/theorems/289322cd-3e58-5a7a-a4a7-b3c6ab864cef
-- title:
--   Multiplication Norm Bound
-- statement:
--   Definitions and structural lemmas for Multiplication Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MultiplicationNormBound.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
theorem UpperTheory.Reformulated.B.MultiplicationNormBound.norm_mul_le {X : Type*} (c : X → ℝ) (hb : ∀ x, |c x| ≤ 1)
    (x : X) (z : ℂ) : ‖(c x : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
theorem UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (c : X → ℝ) (hc : Measurable c) (hb : ∀ x, |c x| ≤ 1) (f : Lp ℂ 2 ν) :
    MemLp (fun x => (c x : ℂ) * f x) 2 ν :=
  (Lp.memLp f).of_le
    ((Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => UpperTheory.Reformulated.B.MultiplicationNormBound.norm_mul_le c hb x (f x))
noncomputable def UpperTheory.Reformulated.B.MultiplicationNormBound.mulL.{u_1} :
    {X : Type u_1} →
      [inst : MeasurableSpace X] →
        {ν : MeasureTheory.Measure X} →
          (c : X → ℝ) →
            Measurable c →
              (∀ (x : X), |c x| ≤ (1 : ℝ)) →
                ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν) →L[ℂ] ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν) :=
  fun {X} _ {ν} c hc hb =>
    LinearMap.mkContinuous
      { toFun := fun f => (UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb f).toLp (fun x => (c x : ℂ) * f x)
        map_add' := fun f g => by
          apply Lp.ext
          filter_upwards [(UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb (f + g)).coeFn_toLp,
            (UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb f).coeFn_toLp,
            (UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb g).coeFn_toLp, Lp.coeFn_add f g,
            Lp.coeFn_add ((UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb f).toLp _)
              ((UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb g).toLp _)] with x h1 h2 h3 h4 h5
          rw [h1, h5, h4, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]
        map_smul' := fun a f => by
          apply Lp.ext
          filter_upwards [(UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb (a • f)).coeFn_toLp,
            (UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb f).coeFn_toLp, Lp.coeFn_smul a f,
            Lp.coeFn_smul a ((UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb f).toLp _)] with x h1 h2 h3 h4
          rw [RingHom.id_apply, h1, h4, h3, Pi.smul_apply, Pi.smul_apply, h2, smul_eq_mul,
            smul_eq_mul, mul_left_comm] }
      1
      (fun f => by
        rw [one_mul]
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [(UpperTheory.Reformulated.B.MultiplicationNormBound.memLp_mul c hc hb f).coeFn_toLp] with x h
        exact h ▸ UpperTheory.Reformulated.B.MultiplicationNormBound.norm_mul_le c hb x (f x))


