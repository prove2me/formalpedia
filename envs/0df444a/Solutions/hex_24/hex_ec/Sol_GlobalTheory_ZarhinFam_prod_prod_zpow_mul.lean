-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.prod_prod_zpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:07.068487+00:00
-- url     : https://prove2.me/submissions/d6db7b3a-58d2-4a62-a87d-dee098db9b04

import Mathlib
import Definitions.hex_e6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZphiPowPr
import Definitions.hex_f0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinKernelLinearAlgebraTrivial
import Theorems.hex_47.hex_a7.Thm_P2M_GlobalTheory_ZarhinFam_zpow_finset_sum__45bb061c857d
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_da.hex_d4.Thm_GlobalTheory_SS_StrictGrp_prod_comm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_47.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_HDiscOmL_prod_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam
namespace GlobalTheory.ZarhinFam
theorem _root_.solution {G : Type} [CommGroup G] (P Q : Matrix (Fin 4) (Fin 4) ℤ) (w : Fin 4 → G)
    (a : Fin 4) : ∏ k, (∏ i, w i ^ Q k i) ^ P a k = ∏ i, w i ^ (P * Q) a i := by
  simp_rw [← Finset.prod_zpow, ← _root_.zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, zpow_finset_sum']
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [mul_comm]
end GlobalTheory.ZarhinFam
