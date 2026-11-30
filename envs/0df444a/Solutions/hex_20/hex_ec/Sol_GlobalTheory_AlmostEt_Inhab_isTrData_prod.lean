-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.isTrData_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:35.709052+00:00
-- url     : https://prove2.me/submissions/aa519c7e-7275-49f8-acab-5f3bbc85779d

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne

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
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution :
    IsTrData (⊥ : Subalgebra ℤ (ℤ × ℤ)) ⊤ (fun x => (x.1 + x.2, x.1 + x.2))
      ![((1 : ℤ), (0 : ℤ)), (0, 1)] ![((1 : ℤ), (0 : ℤ)), (0, 1)] 1 where
  le := bot_le
  e_mem := Subalgebra.one_mem _
  a_mem := fun _ => trivial
  b_mem := fun _ => trivial
  tr_mem := fun x _ => by
    rw [Algebra.mem_bot]; exact ⟨x.1 + x.2, by ext <;> simp⟩
  tr_add := fun x _ y _ => by ext <;> simp <;> ring
  tr_mul := fun β hβ x _ => by
    rw [Algebra.mem_bot] at hβ; obtain ⟨n, rfl⟩ := hβ
    ext <;> simp <;> ring
  left := fun x _ => by ext <;> simp [Fin.sum_univ_two]
  right := fun x _ => by ext <;> simp [Fin.sum_univ_two]
  sum := by ext <;> simp [Fin.sum_univ_two]
end GlobalTheory.AlmostEt.Inhab
