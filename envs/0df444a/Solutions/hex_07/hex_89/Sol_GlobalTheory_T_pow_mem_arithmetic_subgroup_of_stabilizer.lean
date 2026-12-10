-- Prove2me | solution 1 for GlobalTheory.T.pow_mem_arithmetic_subgroup_of_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:48.012871+00:00
-- url     : https://prove2.me/submissions/8c461d08-cfe2-40f8-9464-5f5ed7923edb

import Mathlib
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowMemArithmeticSubgroupOfStabilizer
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowMemArithmeticSubgroupOfStabilizerStatement
import Theorems.hex_2c.hex_f6.Thm_GlobalTheory_UnipKill_pow_mem_of_isUStab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (g : GL (Fin N) E), IsUStab X.Gm X.Λ g → ∃ k : ℕ, 0 < k ∧ g ^ k ∈ X.Γ := by
  first | exact @GlobalTheory.UnipKill.pow_mem_of_isUStab | exact GlobalTheory.UnipKill.pow_mem_of_isUStab | (intros; apply GlobalTheory.UnipKill.pow_mem_of_isUStab <;> assumption)
end _root_.GlobalTheory.T
