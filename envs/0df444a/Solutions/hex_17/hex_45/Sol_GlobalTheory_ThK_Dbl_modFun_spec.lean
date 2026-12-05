-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.modFun_spec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:05:16.233088+00:00
-- url     : https://prove2.me/submissions/be62bcb3-cb7f-436d-b153-d388dbe380c2

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_77.hex_44.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EisCont
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_ThK_Dbl_one_le_height_GL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem solution {f : G2 σ Y → ℂ} (hf : f ∈ modFun σ Y) :
    Continuous f ∧ ∃ (C : ℝ) (N : ℕ), ∀ x, ‖f x‖ ≤ C * (ht2 x : ℝ) ^ N := by
  induction hf using Submodule.span_induction with
  | mem f h => exact ⟨h.1, 1, h.2.imp fun N h x => by simpa using h x⟩
  | zero => exact ⟨continuous_zero, 0, 0, by simp⟩
  | add f g _ _ a b =>
    obtain ⟨a, C, N, hC⟩ := a
    obtain ⟨b, C', N', hC'⟩ := b
    refine ⟨a.add b, max C 0 + max C' 0, max N N', fun x => (norm_add_le _ _).trans ?_⟩
    have := one_le_height_GL2 x
    rw [add_mul]
    refine add_le_add ((hC x).trans ?_) ((hC' x).trans ?_) <;> gcongr <;> simp
  | smul c f _ a =>
    obtain ⟨a, C, N, hC⟩ := a
    exact ⟨a.const_smul c, ‖c‖ * C, N, fun x => by
      rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩
