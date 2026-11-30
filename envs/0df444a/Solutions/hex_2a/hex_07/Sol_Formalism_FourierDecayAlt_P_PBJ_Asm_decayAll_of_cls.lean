-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Asm.decayAll_of_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:47.521829+00:00
-- url     : https://prove2.me/submissions/398afc8f-3bd6-4266-9f80-1552f1fa5cc0

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Asm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.FourierDecayAlt.P.PBJ.Asm
theorem _root_.solution {n : ℕ} (Ψ : G.Mat n → V) (hΨ : KCls Ψ) (q : ℕ) (E : ℝ) (hE : 0 ≤ E) :
    ∃ K : ℝ, U.DecayAll q (fun _ => E) K Ψ := by
  obtain ⟨hs, hc, _⟩ := hΨ
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have hM : ∀ i : ℕ, ∃ M : ℝ, ∀ Z, ‖iteratedFDeriv ℝ i Ψ Z‖ ≤ M := fun i =>
    (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose M hM using hM
  set Mt : ℝ := ∑ i ∈ Finset.range (q + 1), max (M i) 0 with hMt
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hMi : ∀ i ≤ q, M i ≤ Mt := fun i hi =>
    le_trans (le_max_left _ _) (Finset.single_le_sum (f := fun i => max (M i) 0) (fun i _ => le_max_right _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  set R' : ℝ := max R 0
  refine ⟨Mt * (1 + R') ^ E, hs.of_le (by exact_mod_cast le_top), fun i hi Z => ?_⟩
  by_cases hZ : Z ∈ tsupport Ψ
  · have hZR : ‖Z‖ ≤ R' := le_trans (hR Z hZ) (le_max_left _ _)
    have h1 : 0 < 1 + ‖Z‖ := by positivity
    have h2 : (1 + ‖Z‖) ^ E ≤ (1 + R') ^ E := Real.rpow_le_rpow h1.le (by linarith) hE
    have h3 : 0 < (1 + ‖Z‖) ^ E := Real.rpow_pos_of_pos h1 E
    rw [Real.rpow_neg h1.le]
    calc ‖iteratedFDeriv ℝ i Ψ Z‖ ≤ Mt := le_trans (hM i Z) (hMi i hi)
      _ = Mt * (1 + ‖Z‖) ^ E * ((1 + ‖Z‖) ^ E)⁻¹ := by field_simp
      _ ≤ Mt * (1 + R') ^ E * ((1 + ‖Z‖) ^ E)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 h3.le)
          exact mul_le_mul_of_nonneg_left h2 hMt0
  · have h0 : iteratedFDeriv ℝ i Ψ Z = 0 := by
      by_contra hne
      exact hZ (support_iteratedFDeriv_subset i (Function.mem_support.2 hne))
    rw [h0, norm_zero]
    have : 0 < 1 + ‖Z‖ := by positivity
    positivity
end Formalism.FourierDecayAlt.P.PBJ.Asm
