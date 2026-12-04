-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.nsq_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:50:12.467233+00:00
-- url     : https://prove2.me/submissions/3d5644a6-8e06-4544-b3f7-d05044c41df6

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]
theorem solution (μ : @Measure (κ → AF F) (borel _)) {Φ : (κ → AF F) → ℂ} (hΦ : Continuous Φ) (Ψ : (κ → AF F) → ℂ) :
    nsq μ (Φ + Ψ) ≤ 2 * nsq μ Φ + 2 * nsq μ Ψ := by
  have enorm_add_sq_le : ∀ a b : ℂ, ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
    intro a b
    simp only [enorm_eq_nnnorm]
    have : ‖a + b‖₊ ^ 2 ≤ 2 * ‖a‖₊ ^ 2 + 2 * ‖b‖₊ ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have h := norm_add_le a b
      have h0 := norm_nonneg (a + b)
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    exact_mod_cast this
  letI mA : MeasurableSpace (κ → AF F) := borel _
  haveI : BorelSpace (κ → AF F) := ⟨rfl⟩
  unfold nsq
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left ((hΦ.measurable.enorm.pow_const 2).const_mul 2)]
  exact lintegral_mono fun x => enorm_add_sq_le _ _
