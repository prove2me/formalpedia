-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.hilbertSamuelDefect_projectiveSpace_succ_sub_isLittleO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:06.785149+00:00
-- url     : https://prove2.me/submissions/be8897ee-0a98-4af3-b54a-22cb1f727abb

import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Theorems.hex_f6.hex_8f.Thm_ReciprocityTheory_GeometryOfNumbersTheory_isLittleO_pow_mul_log
import Theorems.hex_27.hex_39.Thm_ReciprocityTheory_GeometryOfNumbersTheory_isLittleO_succ_pow_sub
import Theorems.hex_72.hex_a4.Thm_ReciprocityTheory_GeometryOfNumbersTheory_chiP_succ_sub_nonneg
import Theorems.hex_13.hex_0b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_chiP_succ_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (D : ℕ) (hh : ℝ) :
    (fun n => hsDefect D (chiP D) hh (n + 1) - hsDefect D (chiP D) hh n) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1) := by
  obtain ⟨C, hC⟩ := exists_chiP_succ_sub_le D
  have hA : (fun n : ℕ => chiP D (n + 1) - chiP D n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) := by
    refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_mul_log D)
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 := chiP_succ_sub_nonneg D n
    have h1 := hC n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, ← abs_mul]
    calc chiP D (n + 1) - chiP D n ≤ C * (n : ℝ) ^ D * Real.log (n + 1) := h1
      _ = C * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1)) := by ring
      _ ≤ |C * ((n : ℝ) ^ D * Real.log ((n : ℝ) + 1))| := le_abs_self _
  have hB := (isLittleO_succ_pow_sub D).const_mul_left (hh / ((D + 1).factorial : ℝ))
  refine (hA.sub hB).congr (fun n => ?_) (fun n => rfl)
  simp only [hsDefect]
  push_cast
  ring
end ReciprocityTheory.GeometryOfNumbersTheory
