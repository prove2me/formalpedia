-- Prove2me | solution 1 for GlobalTheory.T.sum_rank_one_integral_rescaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:08:33.297542+00:00
-- url     : https://prove2.me/submissions/dcabb18f-dcb2-4ad8-b43b-f485d0e739dc

import Mathlib
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumRankOneIntegralRescaling
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumRankOneIntegralRescalingStatement
import Theorems.hex_20.hex_27.Thm_GlobalTheory_UnipKill_scaleDecomp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (d : ℕ) (ξ : Fin d → Fin N → E) (t : Fin d → E), (∀ j, cc (t j) = t j) → ∃ (k : ℕ) (ξ' : Fin d → Fin N → E) (s : Fin d → E), 0 < k ∧ (∀ j, ξ' j ∈ X.Λ) ∧ (∀ j, ∃ a : E, ξ' j = a • ξ j) ∧ (∀ j, cc (s j) = s j) ∧ (∀ j, IsIntegral ℤ (s j)) ∧ (k : E) • (∑ j, (t j * X.κ0) • rk1 X.Gm (ξ j) (ξ j)) = ∑ j, (X.m * s j * X.κ0) • rk1 X.Gm (ξ' j) (ξ' j) := by
  first | exact @GlobalTheory.UnipKill.scaleDecomp | exact GlobalTheory.UnipKill.scaleDecomp | (intros; apply GlobalTheory.UnipKill.scaleDecomp <;> assumption)
end _root_.GlobalTheory.T
