-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.ample_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:31.4545+00:00
-- url     : https://prove2.me/submissions/5d65305f-0c36-44a5-871f-4bdeffc08cb9

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_81.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_52.hex_27.Thm_GlobalTheory_Cartier_toPic_apply
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_8f.hex_5a.Thm_GlobalTheory_ProjVar_Var_ample_iff_of_toPic_eq
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.CechPic GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (Δ : Y.Dv) (n : ℕ), 0 < n → Y.ample Δ → Y.ample (n • Δ) := by
  intro F _ Y Δ n hn h
  have hL := isLB_toLB Δ
  refine (Var.ample_iff_of_toPic_eq (isLB_lbPow hL n) ?_).2 ((isAmpleLB_pow_iff hL hn).2 h)
  rw [cls_lbPow hL, map_nsmul, toPic_apply]
end GlobalTheory.ProjVar.Var
