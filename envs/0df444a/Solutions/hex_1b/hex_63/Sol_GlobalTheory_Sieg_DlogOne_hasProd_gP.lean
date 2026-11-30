-- Prove2me | solution 1 for GlobalTheory.Sieg.DlogOne.hasProd_gP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:12:23.359692+00:00
-- url     : https://prove2.me/submissions/86be503b-413c-4e95-a7f9-d1a79ab51087

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model Filter Topology
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.DlogOne
open scoped UpperHalfPlane MatrixGroups Manifold
open Filter Topology
namespace GlobalTheory.Sieg.DlogOne
namespace _root_.GlobalTheory.Sieg.DlogOne
theorem _root_.solution {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    HasProd (fun m : ℕ => 1 - q ^ (m + 1) * a) (_root_.GlobalTheory.Sieg.DlogOne.gP q a) := by
  have hs : Summable fun m : ℕ => ‖-(q ^ (m + 1) * a)‖ := by
    have := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (‖q‖ * ‖a‖)
    refine this.congr fun m => ?_
    rw [norm_neg, norm_mul, norm_pow, pow_succ]
    ring
  have hm := multipliable_one_add_of_summable hs
  simp only [← sub_eq_add_neg] at hm
  exact hm.hasProd
end _root_.GlobalTheory.Sieg.DlogOne
end GlobalTheory.Sieg.DlogOne
