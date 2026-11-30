-- Prove2me | Definitions.hex_9f.hex_87.Def_Development_DiscreteGroups_GlobalIrreducibility_TopLeftXAInv
-- name    : Development_DiscreteGroups_GlobalIrreducibility_TopLeftXAInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:35:29.444129+00:00
-- url     : https://prove2.me/theorems/9f87833f-56cf-5d0d-83a2-057f1d0f9594
-- title:
--   Top Left XAInv
-- statement:
--   Definitions and structural lemmas for Top Left XAInv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/TopLeftXAInv.lean

import Definitions.hex_2b.hex_93.Def_Development_DiscreteGroups_GlobalIrreducibility_RankOneTopLeftZero
import Theorems.hex_67.hex_46.Thm_DiscreteGroups_sglob_LConvGenM_rankOne_mul_self
import Theorems.hex_9e.hex_04.Thm_DiscreteGroups_sglob_LConvGenM_rowVector_at_index

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
namespace DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
section RankOne
variable (j : ℕ) (hj : j < n) (hj1 : 1 ≤ j) (ξ : Fin n → k) (hξ : ξ (i0 j hj hj1) ≠ 0)
include hξ
theorem coef_eq : (ξ (i0 j hj hj1))⁻¹ * (ξ (i0 j hj hj1) - 1) = 1 - (ξ (i0 j hj hj1))⁻¹ := by
  field_simp
def xA : GL (Fin n) k :=
  ⟨1 + R1 j hj hj1 ξ, 1 - (ξ (i0 j hj hj1))⁻¹ • R1 j hj hj1 ξ,
    by rw [add_mul, one_mul, mul_sub, mul_one, Matrix.mul_smul, rankOne_mul_self, smul_smul, rowVector_at_index, coef_eq j hj hj1 ξ hξ,
      sub_smul, one_smul]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, rankOne_mul_self, smul_smul, rowVector_at_index, coef_eq j hj hj1 ξ hξ,
      sub_smul, one_smul]; abel⟩
end RankOne
end DiscreteGroups.sglob.LConvGenM


