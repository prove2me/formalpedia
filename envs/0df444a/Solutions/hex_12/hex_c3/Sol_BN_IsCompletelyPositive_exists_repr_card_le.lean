-- Prove2me | solution 1 for BN.IsCompletelyPositive.exists_repr_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:58:20.859338+00:00
-- url     : https://prove2.me/submissions/01899907-8245-4281-b794-be8daf72ba55

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Theorems.hex_b6.hex_6c.Thm_BN_exists_sum_vecMulVec_card_le

set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) :
    ∃ q ≤ Fintype.card n * Fintype.card n, ∃ p : Fin q → n → ℝ,
      (∀ a i, 0 ≤ p a i) ∧ C = ∑ a, vecMulVec (p a) (p a) := by
  obtain ⟨q, p, hp, rfl⟩ := hC
  obtain ⟨q', hq', p', hp', heq⟩ := exists_sum_vecMulVec_card_le q p hp
  exact ⟨q', hq', p', hp', heq⟩
end IsCompletelyPositive
end BN
