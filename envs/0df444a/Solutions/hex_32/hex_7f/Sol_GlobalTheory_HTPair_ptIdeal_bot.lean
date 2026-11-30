-- Prove2me | solution 1 for GlobalTheory.HTPair.ptIdeal_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:09:10.08686+00:00
-- url     : https://prove2.me/submissions/b0e2337d-f9e7-4821-9292-866b45df395e

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective
namespace GlobalTheory.HTPair
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] [HopfAlgebra O A] :
    ptIdeal (⊥ : Subgroup (WithConv (A →ₐ[O] O))) = augIdeal O A := by
  ext a
  simp only [ptIdeal, Ideal.mem_iInf, RingHom.mem_ker, Subtype.forall, Subgroup.mem_bot,
    forall_eq]
  exact Iff.rfl
end GlobalTheory.HTPair
