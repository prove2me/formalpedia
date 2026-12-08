-- Prove2me | solution 1 for GlobalTheory.GLExt.exists_isTest_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:20:11.192089+00:00
-- url     : https://prove2.me/submissions/6736b2c5-f9f5-40bc-89d4-266db37376f3

import Mathlib
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_a5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionLieAlgebraPullbackDet
import Theorems.hex_2f.hex_9f.Thm_GlobalTheory_GLExt_extZ_val
import Theorems.hex_36.hex_bf.Thm_GlobalTheory_GLExt_continuous_toL_val
import Theorems.hex_23.hex_58.Thm_GlobalTheory_GLExt_support_extZ_subset
import Theorems.hex_8f.hex_92.Thm_GlobalTheory_GLExt_contDiffAt_extZ
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_HCA_glH
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
open scoped ContDiff Topology
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open GlobalTheory GlobalTheory.GLExt
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.GLExt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ α : glG E a → ℂ,
    (glH E a).IsSmoothFun α → HasCompactSupport α → ∃ β : Lie E a → ℂ, GlobalTheory.CuspQuot.IsTest (invSet E a) β ∧
      ∀ y : glG E a, β (toL y.1.val) = ((|LinearMap.det ((lmul (toL y.1.val) : Lie E a →L[ℝ] Lie E a) :
        Lie E a →ₗ[ℝ] Lie E a)|⁻¹ : ℝ) : ℂ) * α y := by
  intro E _ _ _ a α hα hc
  have hK : IsCompact ((fun y : glG E a => toL y.1.val) '' tsupport α) := hc.image continuous_toL_val
  have hs : tsupport (extZ α) ⊆ (fun y : glG E a => toL y.1.val) '' tsupport α :=
    closure_minimal (support_extZ_subset α) hK.isClosed
  have hi : tsupport (extZ α) ⊆ invSet E a := hs.trans (by rintro _ ⟨y, _, rfl⟩; exact val_mem_invSet y.1)
  refine ⟨extZ α, ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hs, hi⟩,
    fun y => extZ_val α y⟩
  by_cases hx : x ∈ tsupport (extZ α)
  · exact contDiffAt_extZ hα (hi hx)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)
end GlobalTheory.GLExt
