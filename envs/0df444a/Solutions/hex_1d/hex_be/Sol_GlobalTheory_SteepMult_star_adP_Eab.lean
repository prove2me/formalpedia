-- Prove2me | solution 1 for GlobalTheory.SteepMult.star_adP_Eab
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:04:38.518145+00:00
-- url     : https://prove2.me/submissions/5224a7cb-558b-4af5-9cb8-06d0e32e7f34

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult
theorem solution {R S : ℕ} (a b : Ix R S) (y x : NC R S) :
    (starRingEnd ℂ) (adP (Eab a b) y x) = adP (Eab b a) x y := by
  simp only [adP, Eab, Matrix.single_apply, map_sub, map_mul, apply_ite (starRingEnd ℂ), map_one, map_zero]
  congr 2
  · simp only [and_comm]
  · simp only [eq_comm]
  · simp only [eq_comm]
  · simp only [and_comm]
