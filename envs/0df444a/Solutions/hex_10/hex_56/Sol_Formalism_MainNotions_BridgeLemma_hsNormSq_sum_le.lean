-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.hsNormSq_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:55.18231+00:00
-- url     : https://prove2.me/submissions/86c9d79f-0b91-4e67-a54f-32d86b3e23bf

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Theorems.hex_72.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_hsVec_norm_sq
import Theorems.hex_a6.hex_47.Thm_Formalism_MainNotions_BridgeLemma_hsVec_sum_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass MeasureTheory Formalism.QuantumDeterminants
open scoped ENNReal InnerProductSpace
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {ι : Type} [Fintype ι] (a : ι → ℂ) (X : ι → (Wq →L[ℂ] Wp)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i, hsNormSq (X i) ≤ K) : hsNormSq (∑ i, a i • X i) ≤ K * (∑ i, ‖a i‖) ^ 2 := by
  have h1 : ‖hsVec (∑ i, a i • X i)‖ ≤ (∑ i, ‖a i‖) * Real.sqrt K := by
    rw [hsVec_sum_smul, Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Real.le_sqrt_of_sq_le ?_
    rw [hsVec_norm_sq]; exact h i
  rw [← hsVec_norm_sq]
  calc ‖hsVec (∑ i, a i • X i)‖ ^ 2 ≤ ((∑ i, ‖a i‖) * Real.sqrt K) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = K * (∑ i, ‖a i‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]; ring
end Formalism.MainNotions.BridgeLemma
