-- Prove2me | solution 1 for P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_subst__2be9ea043e7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:58:11.831971+00:00
-- url     : https://prove2.me/submissions/0e048e81-f876-42bc-a70f-aa9a526dcd53

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntProdRename
import Theorems.hex_e2.hex_13.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_add__0382807f8b25
import Theorems.hex_2b.hex_d5.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_mul__f2185a4a980f
import Theorems.hex_3b.hex_df.Thm_P2M_GlobalTheory_FGDepth_CharBound_isIntV_zero__6d87778b8961
import Theorems.hex_e6.hex_a2.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_mul__928d570806b8
import Theorems.hex_d3.hex_8a.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_one__2a37037ac0ef
import Theorems.hex_94.hex_ed.Thm_P2M_GlobalTheory_FGDepth_CharBound_mvIsInt_pow__a711a0e4454e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.CharBound
noncomputable section
variable {C : Type} [Field C]
namespace GlobalTheory.FGDepth.CharBound
theorem _root_.solution {v : AddValuation C (WithTop ℝ)} {σ τ : Type} {a : σ → MvPowerSeries τ C}
    (ha : HasSubst a) (hai : ∀ s, MvIsInt v (a s)) {F : MvPowerSeries σ C} (hF : MvIsInt v F) :
    MvIsInt v (subst a F) := by
  intro β
  rw [coeff_subst ha]
  refine finsum_induction (IsIntV v) isIntV_zero' (fun _ _ => isIntV_add') fun e => ?_
  rw [smul_eq_mul]
  refine isIntV_mul' (hF e) ?_
  exact Finset.prod_induction _ (MvIsInt v) (fun _ _ => mvIsInt_mul') mvIsInt_one'
    (fun s _ => mvIsInt_pow' (hai s) _) β
end GlobalTheory.FGDepth.CharBound
