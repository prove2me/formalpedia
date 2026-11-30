-- Prove2me | solution 1 for GlobalTheory.GaussCompletion.map_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:03:58.78275+00:00
-- url     : https://prove2.me/submissions/7089737f-35e0-4d15-a653-5286f73e336d

import Mathlib
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_ab.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAD
import Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsMvPolynomialSubMapMem
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_GaussCompletion_mem_maximalIdeal_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_35.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_coe_algO
import Theorems.hex_38.hex_e4.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_exists_factor
import Theorems.hex_01.hex_1d.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_val_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open scoped TensorProduct
open GlobalTheory GlobalTheory.GaussCompletion
open IsLocalRing
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
namespace GlobalTheory.GaussCompletion
theorem _root_.solution :
    Ideal.map (algebraMap (𝓞 K) (la.adicCompletionIntegers K)) la.asIdeal =
      maximalIdeal (la.adicCompletionIntegers K) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal_iff, Formalism.MainNotions.Gaps.LocalGlobalPassage.coe_algO, Formalism.MainNotions.Gaps.LocalGlobalPassage.val_alg,
      HeightOneSpectrum.valuation_of_algebraMap, la.intValuation_le_pow_iff_mem, pow_one]
    exact ha
  · intro x hx
    obtain ⟨π, hπ⟩ := la.intValuation_exists_uniformizer
    obtain ⟨d, hd⟩ := Formalism.MainNotions.Gaps.LocalGlobalPassage.exists_factor (K := K) la hπ 1 x
      ((mem_maximalIdeal_iff la x).1 hx)
    rw [hd, pow_one]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [← la.intValuation_lt_one_iff_mem, hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
end GlobalTheory.GaussCompletion
