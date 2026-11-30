-- Prove2me | solution 1 for GlobalTheory.PD.Model.tw_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:01:12.660812+00:00
-- url     : https://prove2.me/submissions/aaa165fe-306c-4c17-a571-efae796a532f

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_b8.hex_95.Thm_GlobalTheory_PD_Model_mem_tw_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)
namespace GlobalTheory.PD.Model
theorem _root_.solution (hx : ∀ i, x i ≠ 0) (m : ℤ) {I : Finset (Fin (d + 1))} {i : Fin (d + 1)} (hi : i ∈ I) :
    tw k x m I = (Submodule.span (rA k x I) {(x i / x 0) ^ m}).restrictScalars k := by
  have h1 : (x 0 / x i) ^ m * (x i / x 0) ^ m = 1 := by
    rw [← mul_zpow, div_mul_div_comm, mul_comm (x 0) (x i), div_self (mul_ne_zero (hx i) (hx 0)), one_zpow]
  ext f
  rw [mem_tw_iff k x hx m hi, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨⟨_, h⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    change (x 0 / x i) ^ m * f * (x i / x 0) ^ m = f
    rw [mul_right_comm, h1, one_mul]
  · rintro ⟨r, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm, h1, mul_one]
    exact r.2
end GlobalTheory.PD.Model
