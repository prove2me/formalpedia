-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.frac_mk_inv_p_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:47:54.358929+00:00
-- url     : https://prove2.me/submissions/166493a0-ff60-46bc-8bab-bbcc2e810d6b

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Theorems.hex_6a.hex_f1.Thm_GlobalTheory_AlmostEt_Inhab_frac_mk_eq_zero_iff
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_K5_Basic_charZero_of_isClo
import Theorems.hex_8b.hex_7b.Thm_GlobalTheory_K5_Basic_not_cong_one_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution (h : IsClo p Ω) :
    (Submodule.Quotient.mk ((p : Ω)⁻¹) : Frac p Ω) ≠ 0 := by
  haveI := GlobalTheory.K5.Basic.charZero_of_isClo h
  rw [Ne, frac_mk_eq_zero_iff]
  intro hi
  refine GlobalTheory.K5.Basic.not_cong_one_zero h 1 one_ne_zero ⟨_, hi, ?_⟩
  rw [pow_one, mul_inv_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), sub_zero]
end GlobalTheory.AlmostEt.Inhab
