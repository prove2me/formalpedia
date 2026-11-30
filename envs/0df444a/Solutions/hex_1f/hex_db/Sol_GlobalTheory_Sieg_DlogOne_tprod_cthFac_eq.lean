-- Prove2me | solution 1 for GlobalTheory.Sieg.DlogOne.tprod_cthFac_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:56.565538+00:00
-- url     : https://prove2.me/submissions/b4f18f78-6f69-4cc7-ab03-78865e25a44b

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Theorems.hex_1b.hex_63.Thm_GlobalTheory_Sieg_DlogOne_hasProd_gP
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_67.hex_7d.Thm_GlobalTheory_Sieg_Model_hasProd_inv
import Theorems.hex_27.hex_c3.Thm_GlobalTheory_Sieg_Model_hasProd_pow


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
theorem _root_.solution {q : ℂ} (hq : ‖q‖ < 1) (c : ℕ) {t : ℂ}
    (h : _root_.GlobalTheory.Sieg.DlogOne.gP q (t ^ c) * _root_.GlobalTheory.Sieg.DlogOne.gP q (t ^ c)⁻¹ ≠ 0) :
    ∏' m : ℕ, _root_.GlobalTheory.Sieg.cthFac c q t (m + 1) =
      _root_.GlobalTheory.Sieg.DlogOne.gP q t ^ (c ^ 2) * _root_.GlobalTheory.Sieg.DlogOne.gP q t⁻¹ ^ (c ^ 2) /
        (_root_.GlobalTheory.Sieg.DlogOne.gP q (t ^ c) * _root_.GlobalTheory.Sieg.DlogOne.gP q (t ^ c)⁻¹) := by
  have hA := (_root_.GlobalTheory.Sieg.Model.hasProd_pow (_root_.GlobalTheory.Sieg.DlogOne.hasProd_gP hq t) (c ^ 2)).mul
    (_root_.GlobalTheory.Sieg.Model.hasProd_pow (_root_.GlobalTheory.Sieg.DlogOne.hasProd_gP hq t⁻¹) (c ^ 2))
  have hB := _root_.GlobalTheory.Sieg.Model.hasProd_inv
    ((_root_.GlobalTheory.Sieg.DlogOne.hasProd_gP hq (t ^ c)).mul (_root_.GlobalTheory.Sieg.DlogOne.hasProd_gP hq (t ^ c)⁻¹)) h
  rw [div_eq_mul_inv, ← (hA.mul hB).tprod_eq]
  congr 1
end _root_.GlobalTheory.Sieg.DlogOne
end GlobalTheory.Sieg.DlogOne
