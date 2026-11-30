-- Prove2me | solution 1 for GlobalTheory.RootSumDual.sgn_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:09.27968+00:00
-- url     : https://prove2.me/submissions/a5f5c65b-108a-4a81-a35e-abf35f947c6e

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
import Theorems.hex_32.hex_da.Thm_GlobalTheory_RootSumDual_tau_val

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
namespace GlobalTheory.RootSumDual
theorem _root_.solution (K : Type) [CommRing K] {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) (i : Fin n) :
    sgn K ρ k (tau hn i) = sgn K ρ k i := by
  unfold sgn; rw [tau_val]; unfold dualIdx; split_ifs <;> first | rfl | (exfalso; omega)
end GlobalTheory.RootSumDual
