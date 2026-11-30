-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_fixed_add_of_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:53:38.14808+00:00
-- url     : https://prove2.me/submissions/5358a370-8347-465b-9ab1-55802ff814d3

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_b0.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_AevalApplySubEvalOneMem
import Theorems.hex_7f.hex_ff.Thm_Formalism_ExponentWindows_aeval_apply_sub_eval_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
namespace Formalism.ExponentWindows
theorem _root_.solution : InvConst := by
  intro k V _ _ _ γ U hU Q₀ hQ hkill w hw
  have hm := aeval_apply_sub_eval_one_mem γ U hU w hw Q₀
  set c := Q₀.eval 1 with hc
  set x := Polynomial.aeval γ Q₀ w with hx
  refine ⟨c⁻¹ • x, w - c⁻¹ • x, ?_, ?_, by abel⟩
  · have h := hkill w
    rw [map_mul, map_sub, Polynomial.aeval_X, map_one] at h
    change (γ - 1) x = 0 at h
    rw [LinearMap.sub_apply] at h
    change γ x - x = 0 at h
    rw [map_smul, sub_eq_zero.mp h]
  · have e : w - c⁻¹ • x = (-c⁻¹) • (x - c • w) := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hQ, neg_smul, neg_smul, one_smul]; abel
    rw [e]
    exact U.smul_mem _ hm
end Formalism.ExponentWindows
