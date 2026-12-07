-- Prove2me | solution 2 for GlobalTheory.RootSumDual.tau_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:50.113183+00:00
-- url     : https://prove2.me/submissions/8d5fb57d-995d-4da8-b4f1-d4e4b50ad8b4

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RootSumDual
theorem solution {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) (i : Fin n) : (tau hn i).val = dualIdx ρ k i.val := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
