-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.expAlong_suppIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:43:33.736913+00:00
-- url     : https://prove2.me/submissions/0a24f0e6-c23b-41e3-b60a-f9801c469dc5

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_d1.hex_ba.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_smul
import Theorems.hex_2c.hex_77.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_X
import Theorems.hex_17.hex_67.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_sum
import Theorems.hex_cb.hex_dd.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_subst
import Theorems.hex_58.hex_9e.Thm_GlobalTheory_FGDepth_DepthAdd_hasSubst_of_constantCoeff_eq_zero
import Theorems.hex_cf.hex_96.Thm_GlobalTheory_FGDepth_DepthAdd_colLin_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)}
  {κ : Type} [Fintype κ] {d : κ → ℕ} (G : ∀ b, LogFGL v (d b)) {ι : κ → Type}
  [∀ b, Fintype (ι b)] (u : ∀ b, ι b → Fin (d b) → C)
omit [CharZero C] [Fintype κ]
namespace GlobalTheory.FGDepth.DepthAdd
theorem _root_.solution (x : Σ b, Fin (d b)) :
    SuppIn {y : Σ b, ι b | y.1 = x.1} (expAlong G u x) := by
  unfold expAlong
  exact suppIn_subst (hasSubst_of_constantCoeff_eq_zero (colLin_const u x.1))
    (fun e => suppIn_sum _ _ fun a _ => suppIn_smul _ (suppIn_X rfl)) _
end GlobalTheory.FGDepth.DepthAdd
