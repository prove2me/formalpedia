-- Prove2me | solution 1 for GlobalTheory.EulerTw.IntRead.mem_KGL_of_thAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:35.890239+00:00
-- url     : https://prove2.me/submissions/7d4ad4fd-97f5-4519-9d54-2c29df7a40a7

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralPropertiesStatement
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSrcMemOrb
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKUConjOfComp
import Theorems.hex_ae.hex_e1.Thm_GlobalTheory_EulerTw_IntRead_thAt_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_29.Thm_GlobalTheory_BCT_GlobLev_mem_KGL_iff_val
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw GlobalTheory.EulerTw.IntRead
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTw.IntRead
theorem _root_.solution (u : Pl E) (k : GLw n (cPl E u)) (hk : thAt u k ∈ GlobalTheory.LFun.KGL u n) :
    k ∈ GlobalTheory.LFun.KGL (cPl E u) n := by
  have hv : ∀ (h : GLw n (cPl E u)) (i j : Fin n),
      Valued.v ((thAt u h).val i j) = Valued.v ((h⁻¹).val j.rev i.rev) := by
    intro h i j
    rw [thAt_apply, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_one, one_pow, one_mul]
    exact (conjLoc_spec (IsCMField.complexConj E).toRingEquiv u).2.2 _
  rw [GlobLev.mem_KGL_iff_val] at hk ⊢
  obtain ⟨h1, h2⟩ := hk
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have := h2 j.rev i.rev
    rw [← map_inv, hv, inv_inv, Fin.rev_rev, Fin.rev_rev] at this
    exact this
  · have := h1 j.rev i.rev
    rwa [hv, Fin.rev_rev, Fin.rev_rev] at this
end GlobalTheory.EulerTw.IntRead
