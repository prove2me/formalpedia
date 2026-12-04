-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.nsq_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:50:45.586699+00:00
-- url     : https://prove2.me/submissions/6dd854f5-5e7b-410b-aa03-faa645a164da

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_80.hex_53.Thm_PositivityTheory_ThKF0_Grow_nsq_pure_lt_top
import Theorems.hex_ef.hex_3a.Thm_PositivityTheory_ThKF0_Grow_nsq_smul
import Theorems.hex_34.hex_a3.Thm_PositivityTheory_ThKF0_Grow_borelV
import Theorems.hex_1c.hex_28.Thm_PositivityTheory_ThKF0_Grow_continuous_of_mem
import Theorems.hex_5d.hex_5d.Thm_PositivityTheory_ThKF0_Split_volume_isAddHaar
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
theorem solution {μ : @Measure (κ → AF F) (borel _)} (hμ : IsHaar μ) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    nsq μ Φ < ⊤ := by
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
  have nsq_add_le : ∀ (μ : @Measure (κ → AF F) (borel _)) {Φ : (κ → AF F) → ℂ}, Continuous Φ → ∀ (Ψ : (κ → AF F) → ℂ),
      nsq μ (Φ + Ψ) ≤ 2 * nsq μ Φ + 2 * nsq μ Ψ := by
    intro μ Φ hΦ Ψ
    letI mA : MeasurableSpace (κ → AF F) := borel _
    haveI : BorelSpace (κ → AF F) := ⟨rfl⟩
    unfold nsq
    rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_add_left ((hΦ.measurable.enorm.pow_const 2).const_mul 2)]
    exact lintegral_mono fun x => enorm_add_sq_le _ _
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, g, hg, rfl⟩ := hx
    haveI := volume_isAddHaar F κ
    haveI := borelV (F := F) (κ := κ)
    refine nsq_pure_lt_top hμ f.continuous ?_ hg
    have := (f.memLp 2 (volume : Measure (V F κ))).2
    have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) this
    simpa using h2
  | zero => simp [nsq]
  | add x x' hx _ h h' =>
    exact (nsq_add_le μ (continuous_of_mem hx) x').trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) h, ENNReal.mul_lt_top (by simp) h'⟩)
  | smul a x _ h => rw [nsq_smul]; exact ENNReal.mul_lt_top (by simp [enorm_eq_nnnorm]) h
