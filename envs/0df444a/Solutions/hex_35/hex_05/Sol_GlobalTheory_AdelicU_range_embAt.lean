-- Prove2me | solution 1 for GlobalTheory.AdelicU.range_embAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:47:19.887016+00:00
-- url     : https://prove2.me/submissions/1eb54bce-c47c-494c-8f6e-dabf43e8aa8d

import Mathlib
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_2a.hex_33.Thm_GlobalTheory_AutFunCompare_continuous_extH
import Theorems.hex_c4.hex_4f.Thm_GlobalTheory_AutFunCompare_continuous_mapH
import Theorems.hex_bf.hex_6f.Thm_GlobalTheory_AutFunCompare_mapH_extH_self
import Theorems.hex_0b.hex_0f.Thm_GlobalTheory_AutFunCompare_mapH_extH_zero
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
variable {σ J}
variable (σ J)
namespace GlobalTheory.AdelicU
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F))) : (embAt σ J S).range = atPts σ J S := by
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact embAt_mem σ J S x) fun g hg => ⟨projAt σ J S g, ?_⟩
  have h := mem_atPts.1 (embAt_mem σ J S (projAt σ J S g))
  have h' := mem_atPts.1 hg
  refine GAd_ext σ J (fun w => ?_) fun v => ?_
  · rw [mem_finPts_iff_forall.1 h.1 w, mem_finPts_iff_forall.1 h'.1 w]
  · by_cases hv : v ∈ S
    · exact proj_embAt σ J S _ ⟨v, hv⟩
    · rw [h.2 v hv, h'.2 v hv]
end GlobalTheory.AdelicU
