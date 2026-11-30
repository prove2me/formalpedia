-- Prove2me | solution 1 for GlobalTheory.SchwartzTranslateLip.translate_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T20:35:46.00281+00:00
-- url     : https://prove2.me/submissions/78ebbaea-5cbd-439c-80a4-70dcc9148998

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Theorems.hex_ea.hex_76.Thm_GlobalTheory_SchwartzTranslateLip_seminorm_translate_sub_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap NNReal ContDiff
open GlobalTheory.Published.Metaplectic
open GlobalTheory GlobalTheory.SchwartzTranslateLip
namespace GlobalTheory.SchwartzTranslateLip
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Seminorm ℂ (SchwartzMap V ℂ)), Continuous p →
    ∃ (q : Seminorm ℂ (SchwartzMap V ℂ)) (M : ℕ), Continuous q ∧ ∀ (a : V) (f : SchwartzMap V ℂ),
      p (SchwartzMap.compSubConstCLM ℂ (-a) f - f) ≤ ‖a‖ * (1 + ‖a‖) ^ M * q f := by
  intro V _ _ p hp
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ) p hp
  set K := s.sup Prod.fst
  set N := s.sup Prod.snd
  refine ⟨(C * 2 ^ K) • (Finset.Iic (K, N + 1)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2,
    K, ?_, fun a f => ?_⟩
  · have h : Continuous ⇑((Finset.Iic (K, N + 1)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) :=
      Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i
    rw [Seminorm.coe_smul]
    exact h.const_smul _
  set S := ((Finset.Iic (K, N + 1)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) f
  have hS0 : 0 ≤ S := apply_nonneg _ _
  have h1 : (s.sup (schwartzSeminormFamily ℂ V ℂ)) (SchwartzMap.compSubConstCLM ℂ (-a) f - f)
      ≤ ‖a‖ * (1 + ‖a‖) ^ K * (2 ^ K * S) := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    exact seminorm_translate_sub_le K N i.1 i.2 (Finset.le_sup (f := Prod.fst) hi)
      (Finset.le_sup (f := Prod.snd) hi) a f
  have h2 := hC (SchwartzMap.compSubConstCLM ℂ (-a) f - f)
  rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul] at h2
  rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul]
  push_cast
  calc p (SchwartzMap.compSubConstCLM ℂ (-a) f - f)
      ≤ (C : ℝ) * (s.sup (schwartzSeminormFamily ℂ V ℂ)) (SchwartzMap.compSubConstCLM ℂ (-a) f - f) := h2
    _ ≤ (C : ℝ) * (‖a‖ * (1 + ‖a‖) ^ K * (2 ^ K * S)) := by gcongr
    _ = _ := by ring
end GlobalTheory.SchwartzTranslateLip
