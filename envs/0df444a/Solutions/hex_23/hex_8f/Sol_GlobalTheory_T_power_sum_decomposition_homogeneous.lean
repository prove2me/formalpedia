-- Prove2me | solution 1 for GlobalTheory.T.power_sum_decomposition_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:36:10.260493+00:00
-- url     : https://prove2.me/submissions/88b6ea36-7403-4e45-952f-634e77f2190c

import Mathlib
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneousStatement
import Theorems.hex_0d.hex_f0.Thm_GlobalTheory_FlagPoly_CoinvTop_exists_eq_sum_pSum_mul_of_isHomogeneous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (F : Pol ι N), F.IsHomogeneous (dimFl ι N + 1) → ∃ Q : ι → ℕ → Pol ι N, (∀ τ k, 1 ≤ k → k ≤ N → (Q τ k).IsHomogeneous (dimFl ι N + 1 - k)) ∧ F = ∑ τ : ι, ∑ k ∈ Finset.Icc 1 N, pSum τ k * Q τ k := by
  first | exact @GlobalTheory.FlagPoly.CoinvTop.exists_eq_sum_pSum_mul_of_isHomogeneous | exact GlobalTheory.FlagPoly.CoinvTop.exists_eq_sum_pSum_mul_of_isHomogeneous | (intros; apply GlobalTheory.FlagPoly.CoinvTop.exists_eq_sum_pSum_mul_of_isHomogeneous <;> assumption)
end _root_.GlobalTheory.T
