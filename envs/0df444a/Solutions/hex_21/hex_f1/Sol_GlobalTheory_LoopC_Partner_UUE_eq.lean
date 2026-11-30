-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.UUE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:34.442952+00:00
-- url     : https://prove2.me/submissions/18f267fc-2fc8-4224-b850-54dc0bec140e

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_54.hex_76.Thm_GlobalTheory_LoopC_Partner_mem_Xplus_iff
import Theorems.hex_0f.hex_96.Thm_GlobalTheory_LoopC_Partner_half_le
import Theorems.hex_5a.hex_c1.Thm_GlobalTheory_LoopC_Partner_UU_eq
import Theorems.hex_8f.hex_80.Thm_GlobalTheory_GenericOrder_frame_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution (F : LFlag S r T) (F' : LFlag S r T') (hL : IsLift Λ F) (hL' : IsLift Λ F')
    (hF : ∀ b, frame F b ∈ Λ) (hF' : ∀ b, frame F' b ∈ Λ) : UUE Λ F F' = Xplus F ⊔ Xplus F' := by
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (fun v hv => ?_) (fun v hv => ?_))
  · rw [UU_eq]
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    exact Submodule.add_mem_sup (half_le F hL hx).2 (half_le F' hL' hy).2
  · obtain ⟨a, rfl⟩ := (mem_Xplus_iff _ v).1 hv
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [UU_eq]
    exact Submodule.mem_sup_left (GenericOrder.frame_mem Λ F hL hF j)
  · obtain ⟨a, rfl⟩ := (mem_Xplus_iff _ v).1 hv
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [UU_eq]
    exact Submodule.mem_sup_right (GenericOrder.frame_mem Λ F' hL' hF' j)
end GlobalTheory.LoopC.Partner
