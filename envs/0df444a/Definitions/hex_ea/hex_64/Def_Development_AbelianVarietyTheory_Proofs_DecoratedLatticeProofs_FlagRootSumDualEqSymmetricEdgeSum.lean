-- Prove2me | Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T19:48:56.504169+00:00
-- url     : https://prove2.me/theorems/ea641039-222a-4d4a-9780-a3ff772c0880
-- title:
--   Flag Root Sum Dual Eq Symmetric Edge Sum
-- statement:
--   Definitions and structural lemmas for Flag Root Sum Dual Eq Symmetric Edge Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagRootSumDualEqSymmetricEdgeSum.lean

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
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
namespace GlobalTheory.RootSumDual
theorem dualIdx_lt {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) (i : ℕ) (hi : i < n) : dualIdx ρ k i < n := by
  unfold dualIdx; split_ifs <;> omega
theorem dualIdx_invol {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) (i : ℕ) (hi : i < n) :
    dualIdx ρ k (dualIdx ρ k i) = i := by
  unfold dualIdx; split_ifs <;> omega
def tau {ρ k n : ℕ} (hn : n = 2 * ρ + k + 1) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (fun i => ⟨dualIdx ρ k i.val, dualIdx_lt hn i.val i.2⟩)
    (fun i => Fin.ext (dualIdx_invol hn i.val i.2))
def sgn (K : Type) [CommRing K] (ρ k : ℕ) {n : ℕ} (i : Fin n) : K := if i.val = ρ + k then -1 else 1
end GlobalTheory.RootSumDual
namespace GlobalTheory.RootSumDual
end GlobalTheory.RootSumDual
end


