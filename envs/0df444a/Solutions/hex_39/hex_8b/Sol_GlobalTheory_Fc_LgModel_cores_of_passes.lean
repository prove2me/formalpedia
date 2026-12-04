-- Prove2me | solution 1 for GlobalTheory.Fc.LgModel.cores_of_passes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:39:10.124375+00:00
-- url     : https://prove2.me/submissions/deb14604-43b7-4014-aa8b-3de6e71ef1dd

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Theorems.hex_d1.hex_0f.Thm_GlobalTheory_Fc_LgModel_congr_frame
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Fc_RowE_imp
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_Fc_Row_imp
import Theorems.hex_1a.hex_62.Thm_GlobalTheory_Fc_eventuallyAllScaleContexts_and_of_both
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_5c.hex_0e.Thm_GlobalTheory_Mem_Top_Enl_KsC_eq
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Mem_Top_Enl_fixedCoefficientField_eq
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_10.hex_83.Thm_GlobalTheory_Mem_Top_evG_of_ev
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LgModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R : V4.Slot} {Bd : BdT} {Lk : LkT Bd}
namespace GlobalTheory.Fc.LgModel
theorem _root_.solution (hK : GroupRetwisting.BaseCond KP) (h1 : V4.ExTrue KP Q) (h2 : V4.Export Q) (h3 : V4.Retwist Q Q') :
    EvG fun K => ∃ X f T c, Q' K X f T c := by
  refine (hK.ex.inter (evG_of_ev (eventuallyAllScaleContexts_and_of_both h1 (eventuallyAllScaleContexts_and_of_both h2 h3)))).imp ?_
  rintro K _ _ _ _ ⟨⟨P, f₀, hP₀, hks⟩, ⟨S₁, P₁, A, S₂, a₁, a₂, hlg⟩, hex, hre⟩
  obtain ⟨B, f, hB, hf, hKP, hH₁, hH₂⟩ := hks (S₁ P f₀) (fun F F₀ => S₂ P f₀ F F₀ {1, f₀.del, f₀.del'}) (a₁ _ _)
    (fun F F₀ => a₂ _ _ F F₀ _)
  subst hB
  obtain rfl := eq_of_heq hf
  have hs : (TwDat.untw B (P₁ B.toPre f B.KsC B.fixedCoefficientFieldInComplex)).set f = {1, f.del, f.del'} := by
    refine Set.union_eq_left.2 ?_
    rintro _ ⟨w, rfl⟩
    change (if _ then f.del' else f.del) * 1 ∈ _
    rw [mul_one]
    split_ifs
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  obtain ⟨C, W, V, S, N, G, c, hQ⟩ := hlg B f (TwDat.untw B (P₁ B.toPre f B.KsC B.fixedCoefficientFieldInComplex)) hP₀
    ⟨hH₁, by rw [hs]; exact hH₂⟩ (Finset.Subset.refl _) (fun w v hv => absurd hv (Finset.notMem_empty _)) hKP
  obtain ⟨B', f', T', hEnl, hf', hpl, hAv, hS, hfin⟩ := hre ⟨B, C, W, V, S, N, G⟩ f _ c hQ (hex ⟨B, C, W, V, S, N, G⟩ f _ c hQ)
    (A B.toPre f B.KsC B.fixedCoefficientFieldInComplex) (fun P g Ξ => S₂ P g B.KsC B.fixedCoefficientFieldInComplex Ξ) (fun P g Ξ => a₂ P g _ _ Ξ)
  have hP : B'.toPre = B.toPre := hEnl.1
  have hk : B'.KsC = B.KsC := hEnl.KsC_eq
  have hl : B'.fixedCoefficientFieldInComplex = B.fixedCoefficientFieldInComplex := hEnl.fixedCoefficientField_eq
  have hO' : K.Over B'.toPre := hP ▸ hP₀
  obtain ⟨C', W', V', S', N', G', c', hQ'⟩ := hlg B' f' T' hO'
    ⟨by rw [hk, hl, congr_frame S₁ hP hf']; exact hH₁, by rw [hk, hl]; exact hS⟩
    (by rw [hk, hl, congr_frame P₁ hP hf', hpl]; exact Finset.Subset.refl _)
    (by rw [hk, hl, congr_frame A hP hf']; exact hAv) (hK.enl B B' f f' hEnl hf' hKP)
  exact ⟨⟨B', C', W', V', S', N', G'⟩, f', T', c', (hfin C' W' V' S' N' G' c' hQ').2⟩
end GlobalTheory.Fc.LgModel
