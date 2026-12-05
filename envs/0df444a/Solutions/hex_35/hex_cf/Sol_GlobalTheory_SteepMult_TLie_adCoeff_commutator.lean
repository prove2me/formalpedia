-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.adCoeff_commutator
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:07:54.451417+00:00
-- url     : https://prove2.me/submissions/19b217cb-780c-4f8b-b2a9-ba8fa56a52f7

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Theorems.hex_ae.hex_82.Thm_GlobalTheory_SteepMult_TLie_adCoeff_eq
import Theorems.hex_80.hex_7e.Thm_GlobalTheory_SteepMult_TLie_sum_adP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
theorem solution {Y Z : Mat R S} (hY : IsKC Y) (hZ : IsKC Z) (y w : NC R S) :
    adP (Y * Z - Z * Y) y w = ∑ x, adP Y y x * adP Z x w - ∑ x, adP Z y x * adP Y x w := by
  have h1 := sum_adP hY (Z * eNC w - eNC w * Z) y
  have h2 := sum_adP hZ (Y * eNC w - eNC w * Y) y
  simp only [← adCoeff_eq] at h1 h2
  rw [h1, h2, adCoeff_eq, ← Matrix.sub_apply]
  refine congrFun (congrFun ?_ _) _
  simp only [mul_sub, sub_mul, mul_assoc]
  abel
