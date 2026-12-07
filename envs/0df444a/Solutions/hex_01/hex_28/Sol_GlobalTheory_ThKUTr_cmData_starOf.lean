-- Prove2me | solution 1 for GlobalTheory.ThKUTr.cmData_starOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:16:07.060077+00:00
-- url     : https://prove2.me/submissions/f711a7f7-089a-4f5f-b8af-00a7c15b2292

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
import Theorems.hex_4a.hex_a1.Thm_GlobalTheory_ThKUTr_cmConj_ne_id
import Theorems.hex_1f.hex_1b.Thm_GlobalTheory_ThKUTr_cmConj_fixed
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_ThKUTr_exists_sub_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr
namespace GlobalTheory.ThKUTr
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x), IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → @Formalism.BasicNotions.CMData F E _ _ _ _ (GlobalTheory.ThKUTr.starOf σ hσ) _ := by
  intro F E _ _ _ _ _ σ hσ h hU
  letI := GlobalTheory.ThKUTr.starOf σ hσ
  refine ⟨⟨h.2.1, fun φ a => h.2.2.2 φ a, fun P hP => ?_⟩, h.1, h.2.2.1, fun a => cmConj_fixed h a⟩
  obtain ⟨θ, hθ⟩ := exists_sub_notMem σ (cmConj_ne_id h) hU P hP.ne_top
  exact ⟨θ, intRestr σ θ, rfl, hθ⟩
end GlobalTheory.ThKUTr
