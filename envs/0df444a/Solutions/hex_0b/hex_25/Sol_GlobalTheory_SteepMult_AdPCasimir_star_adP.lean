-- Prove2me | solution 1 for GlobalTheory.SteepMult.AdPCasimir.star_adP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:43:24.520063+00:00
-- url     : https://prove2.me/submissions/ed9cae8a-722e-45e4-aed0-3c96c34138b7

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonality
import Theorems.hex_63.hex_73.Thm_GlobalTheory_SteepMult_AdPCasimir_adP_Eab_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.AdPCasimir
variable {R S : ℕ}
theorem solution (a b : Ix R S) (y z : NC R S) :
    (starRingEnd ℂ) (adP (Eab b a) y z) = adP (Eab b a) y z := by
  rw [adP_Eab_eq]
  split_ifs <;> simp
