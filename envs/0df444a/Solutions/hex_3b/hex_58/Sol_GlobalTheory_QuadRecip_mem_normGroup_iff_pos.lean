-- Prove2me | solution 1 for GlobalTheory.QuadRecip.mem_normGroup_iff_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:40.183499+00:00
-- url     : https://prove2.me/submissions/326a6486-b87a-4f69-85e6-4838c0af4206

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_15.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCount
import Definitions.hex_dd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIffEtaProd
import Theorems.hex_3a.hex_7c.Thm_GlobalTheory_QuadRecip_mem_normGroup_of_pos
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_79.hex_b4.Thm_GlobalTheory_QuadSymbol_SignCount_neg_one_not_mem_normGroup
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open GlobalTheory GlobalTheory.QuadRecip
open GlobalTheory.QuadSymbol
namespace GlobalTheory.QuadRecip
theorem _root_.solution {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] (hL : IsTotallyComplex L)
    {w : InfinitePlace K} (hw : w.IsReal) (z : (w.Completion)ˣ) :
    z ∈ normGroup K L w.Completion ↔
      0 < InfinitePlace.Completion.ringEquivRealOfIsReal hw (z : w.Completion) := by
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  refine ⟨fun hz => ?_, mem_normGroup_of_pos hw z⟩
  have hne : e (z : w.Completion) ≠ 0 := (map_ne_zero e).2 z.ne_zero
  refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hne.symm
  have hm : (-z) ∈ normGroup K L w.Completion :=
    mem_normGroup_of_pos hw (-z) (by rw [Units.val_neg, map_neg]; exact neg_pos.2 hlt)
  have h1 : (-1 : (w.Completion)ˣ) = z * (-z)⁻¹ := by rw [inv_neg, mul_neg, mul_inv_cancel]
  exact SignCount.neg_one_not_mem_normGroup hL hw (h1 ▸ mul_mem hz (inv_mem hm))
end GlobalTheory.QuadRecip
