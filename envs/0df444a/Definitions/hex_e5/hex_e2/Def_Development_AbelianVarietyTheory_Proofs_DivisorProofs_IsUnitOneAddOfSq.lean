-- Prove2me | Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:22:09.886532+00:00
-- url     : https://prove2.me/theorems/e5e2e2d0-390d-558c-96c5-11739fc0bf21
-- title:
--   Is Unit One Add Of Sq
-- statement:
--   Definitions and structural lemmas for Is Unit One Add Of Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitOneAddOfSq.lean

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
namespace GlobalTheory.AltConv
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
abbrev Mat (E : Type) [Field E] [NumberField E] (a : ℕ) : Type := Matrix (Fin a) (Fin a) (Cinf E)
def toLA : Mat E a ≃+ Lie E a := Matrix.ofAddEquiv.symm
def mulL (P : Mat E a) : Lie E a →ₗ[ℝ] Lie E a where
  toFun w := toL (P * Matrix.of w)
  map_add' x y := by
    show toL (P * (Matrix.of x + Matrix.of y)) = _
    rw [Matrix.mul_add]; rfl
  map_smul' c x := by
    show toL (P * (c • Matrix.of x)) = _
    rw [Matrix.mul_smul]; rfl
theorem mulL_mul (P P' : Mat E a) : mulL P * mulL P' = mulL (P * P') := by
  refine LinearMap.ext fun w => ?_
  show toL (P * (P' * Matrix.of w)) = toL (P * P' * Matrix.of w)
  rw [Matrix.mul_assoc]
theorem mulL_zero : mulL (0 : Mat E a) = 0 := by
  refine LinearMap.ext fun w => ?_
  show toL ((0 : Mat E a) * Matrix.of w) = 0
  rw [Matrix.zero_mul]; rfl
def shear (P : Mat E a) (hP : P * P = 0) : Lie E a ≃ₗ[ℝ] Lie E a :=
  LinearEquiv.ofLinear (1 + mulL P) (1 - mulL P)
    (by
      show (1 + mulL P) * (1 - mulL P) = 1
      calc (1 + mulL P) * (1 - mulL P) = 1 - mulL P * mulL P := by noncomm_ring
        _ = 1 := by rw [mulL_mul, hP, mulL_zero, sub_zero])
    (by
      show (1 - mulL P) * (1 + mulL P) = 1
      calc (1 - mulL P) * (1 + mulL P) = 1 - mulL P * mulL P := by noncomm_ring
        _ = 1 := by rw [mulL_mul, hP, mulL_zero, sub_zero])
def sqBall (r : ℝ) : Set (Lie E a) := {y | ‖y‖ ≤ r ∧ Matrix.of y * Matrix.of y = 0}
def act (p : Lie E a × Lie E a) : Lie E a := toL ((1 + Matrix.of p.1) * Matrix.of p.2)
end GlobalTheory.AltConv


