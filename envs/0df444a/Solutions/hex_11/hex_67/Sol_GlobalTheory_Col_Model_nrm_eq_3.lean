-- Prove2me | solution 3 for GlobalTheory.Col.Model.nrm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:47.597698+00:00
-- url     : https://prove2.me/submissions/3c333795-b4a4-431a-992e-e788a63fb162

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 1 ≤ m)
theorem solution (x : lev R p (m + 1)) : nrm p m hm x = Algebra.norm (lev R p m) (S := UpL R p m hm) x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold UpL; first | rfl | ring | abel | norm_num | simp_all | grind)
