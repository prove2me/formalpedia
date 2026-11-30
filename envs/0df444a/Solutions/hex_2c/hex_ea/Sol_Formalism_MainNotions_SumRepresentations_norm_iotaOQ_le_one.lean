-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.norm_iotaOQ_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:53:42.552404+00:00
-- url     : https://prove2.me/submissions/d25f850b-4040-4579-b6e8-69528133703b

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_82.hex_ee.Thm_Formalism_MainNotions_SumRepresentations_norm_le_one_of_root
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (a : N.O i) : ‖iotaOQ N A i a‖ ≤ 1 := by
  obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[N.l i]) a
  refine norm_le_one_of_root _ (p.map ((iotaOQ N A i).comp (algebraMap ℤ_[N.l i] (N.O i)))) (hp.map _)
    (fun k => ?_) ?_
  · rw [coeff_map]
    have : ((iotaOQ N A i).comp (algebraMap ℤ_[N.l i] (N.O i))) (p.coeff k) =
        algebraMap ℚ_[N.l i] (Qbar (N.l i)) ((p.coeff k : ℤ_[N.l i]) : ℚ_[N.l i]) := A.iotaQ_alg i _
    rw [this, norm_algebraMap']
    exact PadicInt.norm_le_one _
  · rw [eval_map, ← hom_eval₂, hpa, map_zero]
end Formalism.MainNotions.SumRepresentations
