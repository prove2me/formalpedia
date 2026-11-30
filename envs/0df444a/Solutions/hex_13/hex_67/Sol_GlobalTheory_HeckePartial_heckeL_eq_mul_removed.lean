-- Prove2me | solution 1 for GlobalTheory.HeckePartial.heckeL_eq_mul_removed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:01:19.368221+00:00
-- url     : https://prove2.me/submissions/a51dd3a1-1b15-447b-aba0-9ba5a65612a4

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DedekindZetaEulerProductMulSubOneEntireNeZero
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Theorems.hex_fc.hex_02.Thm_GlobalTheory_HeckePartial_removed_ne_zero
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_96.hex_e2.Thm_GlobalTheory_LFun_Converges_hasProd
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_be.hex_f8.Thm_GlobalTheory_LFun_converges_heckeFam
import Theorems.hex_36.hex_55.Thm_GlobalTheory_LFun_locL_heckeFam
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar)
open GlobalTheory.LFun GlobalTheory.HeckeOne
open GlobalTheory.CMVal (eulerFactor IsHeckeL)
open GlobalTheory GlobalTheory.HeckePartial
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.HeckePartial
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 K))) {χ : HChar K} (hu : χ.IsUnitary) {s a : ℂ}
    (hs : 1 < s.re) (ha : HasProd (eulerFactor χ s) a) : heckeL (T : Set _) χ s = a * removed T χ s := by
  have h1 := (converges_heckeFam (T : Set _) hu hs).hasProd
  have h2 : HasProd (fun w => locL (heckeFam χ) w s) _ :=
    HasProd.mul_compl (s := (T : Set _)) (Finset.hasProd T fun w => locL (heckeFam χ) w s) h1
  have h3 : a = (∏ w ∈ T, locL (heckeFam χ) w s) * heckeL (T : Set _) χ s := by
    refine ha.unique ?_
    exact (funext (fun w => locL_heckeFam χ w s) : (fun w => locL (heckeFam χ) w s) = eulerFactor χ s) ▸ h2
  have h4 : (∏ w ∈ T, locL (heckeFam χ) w s) = (removed T χ s)⁻¹ := by
    rw [removed, ← Finset.prod_inv_distrib]; rfl
  have h5 := removed_ne_zero T hu (s := s) (by linarith)
  rw [h3, h4]
  field_simp
end GlobalTheory.HeckePartial
