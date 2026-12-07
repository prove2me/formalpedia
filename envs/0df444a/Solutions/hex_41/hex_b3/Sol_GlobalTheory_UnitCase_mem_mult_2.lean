-- Prove2me | solution 2 for GlobalTheory.UnitCase.mem_mult
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:50.413081+00:00
-- url     : https://prove2.me/submissions/ecad1f63-8781-42d7-990f-68283ff97d9a

import Mathlib
import Definitions.hex_58.hex_f4.Def_Formalism_DropLevelBounds_Statement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WtAddSingle
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LeWeightOfCoeffPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UnitaryBoundIntegral Formalism.IncomingBounds ReciprocityTheory.PGsh
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitCase
variable {C : Type} [Field C] {σ κ : Type}
theorem solution {O : Subring C} {l : ℕ} {x : C} : x ∈ mult O l ↔ ∃ o ∈ O, (l : C) * o = x := by 
  exact Iff.rfl
