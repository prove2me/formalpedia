-- Prove2me | solution 1 for GlobalTheory.IdealZetaSum.sum_absNorm_rpow_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:12.120967+00:00
-- url     : https://prove2.me/submissions/fb17827d-0175-47c5-af1d-e55753b85b24

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_08.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBound
import Theorems.hex_1e.hex_bc.Thm_GlobalTheory_IdealZetaSum_sum_Ioc_rpow_neg_le
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IdealZetaSum_sum_zeta_pow_mul_rpow_le
import Theorems.hex_4a.hex_e0.Thm_GlobalTheory_ncard_ideal_absNorm_eq_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
open scoped ArithmeticFunction.zeta
open GlobalTheory GlobalTheory.IdealZetaSum
namespace GlobalTheory.IdealZetaSum
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (s : ℝ), 1 < s →
    ∀ (S : Finset (Ideal (𝓞 K))), (∀ I ∈ S, I ≠ ⊥) →
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ Module.finrank ℚ K := by
  intro K _ _ s hs S hS
  classical
  set N := S.sup (fun I => Ideal.absNorm I) with hN
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun n _ => by positivity)
    (sum_Ioc_rpow_neg_le hs N) _)
  refine le_trans ?_ (sum_zeta_pow_mul_rpow_le s N _)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := Ioc 0 N) (g := fun I => Ideal.absNorm I)]
  · refine sum_le_sum fun n hn => ?_
    rw [sum_congr rfl (g := fun _ => (n : ℝ) ^ (-s))
      (fun I hI => by rw [(mem_filter.mp hI).2]), sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.cast_le]
    refine le_trans ?_ (ncard_ideal_absNorm_eq_le K (mem_Ioc.mp hn).1.ne')
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun I hI => (mem_filter.mp (mem_coe.mp hI)).2)
      (Ideal.finite_setOfPred_absNorm_eq n)
  · intro I hI
    rw [mem_Ioc]
    exact ⟨Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hS I hI),
      le_sup (f := fun I => Ideal.absNorm I) hI⟩
end GlobalTheory.IdealZetaSum
