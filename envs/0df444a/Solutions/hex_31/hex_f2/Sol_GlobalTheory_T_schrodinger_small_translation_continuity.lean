-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_small_translation_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:33.61932+00:00
-- url     : https://prove2.me/submissions/99a4269e-0bb0-42fc-8e7e-858e42c53ec9

import Mathlib
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_1f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuityStatement
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_33.hex_2a.Thm_GlobalTheory_ArchUniq_SchrLip_schrF_sub_seminorm_le_abs
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : V → V → ℝ), GlobalTheory.ArchUniq.IsPairing P → ∀ (u : V × V) (s₀ : Finset (ℕ × ℕ)), ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (t : ℝ), |t| ≤ 1 → ∀ (h g : 𝓢(V, ℂ)), ⇑g = GlobalTheory.ArchUniq.schrF P (t • u) ⇑h → (s₀.sup (schwartzSeminormFamily ℂ V ℂ)) (g - h) ≤ C * |t| * (s.sup (schwartzSeminormFamily ℂ V ℂ)) h := by
  first | exact @GlobalTheory.ArchUniq.SchrLip.schrF_sub_seminorm_le_abs | exact GlobalTheory.ArchUniq.SchrLip.schrF_sub_seminorm_le_abs | (intros; apply GlobalTheory.ArchUniq.SchrLip.schrF_sub_seminorm_le_abs <;> assumption)
end _root_.GlobalTheory.T
