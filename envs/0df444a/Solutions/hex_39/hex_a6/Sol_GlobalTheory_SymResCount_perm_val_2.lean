-- Prove2me | solution 2 for GlobalTheory.SymResCount.perm_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:52:35.549705+00:00
-- url     : https://prove2.me/submissions/95a11585-c8a6-4556-a213-0a4e23002241

import Mathlib
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPatOne
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_f5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateSymmetricUnipotentPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymResCount
open Formalism.L2.DIV
theorem solution {r ρ κ : ℕ} (hr : κ + ρ ≤ r) (i : Fin r) : (perm r ρ κ hr i).val = permFn ρ κ i.val := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
