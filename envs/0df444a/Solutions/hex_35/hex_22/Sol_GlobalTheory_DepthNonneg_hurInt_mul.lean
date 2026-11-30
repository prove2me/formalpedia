-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:33:08.425109+00:00
-- url     : https://prove2.me/submissions/ee94a2b8-f86f-4194-892e-d2c9d85a0662

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_44.hex_19.Thm_GlobalTheory_DepthNonneg_mfact_fintype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ : Type} [Fintype σ] {g h : MvPowerSeries σ C} (hg : HurInt v g)
    (hh : HurInt v h) : HurInt v (g * h) := by
  classical
  intro α
  rw [coeff_mul, Finset.mul_sum]
  refine Subring.sum_mem _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have key : (mfact α : C) * (coeff p.1 g * coeff p.2 h) =
      (∏ i, (((p.1 i + p.2 i).choose (p.2 i) : ℕ) : C)) *
        ((mfact p.1 * coeff p.1 g) * (mfact p.2 * coeff p.2 h)) := by
    rw [mfact_fintype, mfact_fintype, mfact_fintype, ← hp]
    have : ∀ i, (((p.1 + p.2) i).factorial : C) =
        (((p.1 i + p.2 i).choose (p.2 i) : ℕ) : C) * ((p.1 i).factorial : C) * ((p.2 i).factorial : C) := by
      intro i
      rw [Finsupp.add_apply, ← Nat.add_choose_mul_factorial_mul_factorial (p.1 i) (p.2 i)]
      push_cast; ring
    simp_rw [this, Finset.prod_mul_distrib]
    ring
  rw [key]
  exact Subring.mul_mem _ (Subring.prod_mem _ fun i _ => natCast_mem _ _)
    (Subring.mul_mem _ (hg _) (hh _))
end GlobalTheory.DepthNonneg
