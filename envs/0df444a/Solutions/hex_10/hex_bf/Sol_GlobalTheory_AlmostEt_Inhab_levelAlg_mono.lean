-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.levelAlg_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:45.989796+00:00
-- url     : https://prove2.me/submissions/c018fa46-fc82-44ff-85aa-7ece7b19d0ca

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Theorems.hex_16.hex_a6.Thm_GlobalTheory_AlmostEt_Inhab_zS_succ_pow
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_AlmostEt_Inhab_qS_succ_pow
import Theorems.hex_8e.hex_9b.Thm_GlobalTheory_AlmostEt_Inhab_zS_mem
import Theorems.hex_55.hex_d9.Thm_GlobalTheory_AlmostEt_Inhab_qS_mem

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
theorem _root_.solution (T : Tower p Ω) : Monotone (levelAlg T) := by
  refine monotone_nat_of_le_succ fun n => Algebra.adjoin_le ?_
  rintro x (rfl | rfl)
  · rw [← zS_succ_pow]; exact Subalgebra.pow_mem _ (zS_mem T _) _
  · rw [← qS_succ_pow]; exact Subalgebra.pow_mem _ (qS_mem T _) _
end GlobalTheory.AlmostEt.Inhab
