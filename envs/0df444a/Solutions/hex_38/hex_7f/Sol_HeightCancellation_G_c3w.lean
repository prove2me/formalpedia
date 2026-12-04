-- Prove2me | solution 1 for HeightCancellation.G.c3w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:54:07.328924+00:00
-- url     : https://prove2.me/submissions/d73fef4c-d386-4458-9aea-6b68c6c5a634

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_fd.hex_73.Thm_HeightCancellation_G_bmul
import Theorems.hex_92.hex_99.Thm_HeightCancellation_G_bd_ct
import Theorems.hex_1c.hex_a8.Thm_HeightCancellation_G_bdA
import Theorems.hex_3f.hex_f2.Thm_HeightCancellation_G_flagW
import Theorems.hex_ed.hex_5e.Thm_HeightCancellation_G_frame_up
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_45.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_det_eq_blocks
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_03.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_wEmb_strictMono
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_04.hex_53.Thm_HeightCancellation_G_grNorm_of
import Theorems.hex_f0.hex_40.Thm_HeightCancellation_G_gram_pull
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
namespace HeightCancellation.G
theorem _root_.solution : GradedLineNormsW := by
  intro E _ _ _ H D l Xo c Y S K _ ι _ Φ _ y M 𝔐 tie 𝔐' Fl pr j z F τ B h G ht hF hfr ⟨bB, tB, dB, bh, dh, hv⟩ bG pG _ hG k
  have e : wBlock (hᴴ * G * h) = (wBlock h)ᴴ * wBlock G * wBlock h := by
    rw [(bmul ((bd_ct bh).mul bG) bh).2, (bmul (bd_ct bh) bG).2]; rfl
  rw [e]
  refine grNorm_of 𝔐' (frame_up ht (.inl τ) hfr) (gram_pull ht.1 hG) (pG.submatrix (wEmb_strictMono _ _).injective)
    (flagW ht hF τ) (U := wBlock B) (fun a b hab => tB (wEmb_strictMono _ _ hab))
    (fun h0 => dB (by rw [bB.det_eq_blocks, h0, mul_zero])) (fun h0 => dh (by rw [bh.det_eq_blocks, h0, mul_zero]))
    (fun a b => ?_) k
  rw [← (bmul (bdA hF τ).1 bB).2]
  exact hv _ _
end HeightCancellation.G
