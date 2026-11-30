-- Prove2me | solution 1 for GlobalTheory.LKTorus.Model.u_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:09:28.796718+00:00
-- url     : https://prove2.me/submissions/7b437f52-b63f-459e-bd1f-239f95c2aad8

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
import Theorems.hex_51.hex_80.Thm_GlobalTheory_LKTorus_Model_mem_normSub_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.Model
open Complex
namespace GlobalTheory.LKTorus.Model
theorem _root_.solution : (⟨u, u_mem⟩ : fixU ℝ conjCC) ∉ normSub ℝ conjCC := by
  rw [mem_normSub_iff]
  rintro ⟨t, x, h⟩
  have h' : ((1, -1) : ℂ × ℂ) = algebraMap ℝ (ℂ × ℂ) t * (x * conjCC x) := h
  have h1 := congrArg (fun z : ℂ × ℂ => z.1.re) h'
  have h2 := congrArg (fun z : ℂ × ℂ => z.2.re) h'
  simp only [conjCC_apply, Prod.fst_mul, Prod.snd_mul, Complex.mul_conj, Prod.algebraMap_apply,
    Complex.coe_algebraMap, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re, Complex.neg_re] at h1 h2
  have a := Complex.normSq_nonneg (x : ℂ × ℂ).1
  have b := Complex.normSq_nonneg (x : ℂ × ℂ).2
  rcases le_total 0 (t : ℝ) with ht | ht
  · nlinarith [mul_nonneg ht b]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos ht (neg_nonpos.mpr a)]
end GlobalTheory.LKTorus.Model
