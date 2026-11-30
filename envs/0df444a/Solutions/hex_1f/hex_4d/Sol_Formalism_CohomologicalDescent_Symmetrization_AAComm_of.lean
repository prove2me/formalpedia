-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.AAComm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:10.834682+00:00
-- url     : https://prove2.me/submissions/e7d6a742-c8ef-47d3-88b3-b7288663159d

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_bb.hex_74.Thm_Formalism_CohomologicalDescent_Symmetrization_permTensor_eq_permSecond_mul_permFirst
import Theorems.hex_e0.hex_3d.Thm_Formalism_CohomologicalDescent_Symmetrization_permFirst_commute_onModule
import Theorems.hex_26.hex_94.Thm_Formalism_CohomologicalDescent_Symmetrization_permFirst_commute_unitSecond
import Theorems.hex_70.hex_34.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_jucysMurphy_of_commute
import Theorems.hex_7c.hex_ba.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_C_jucysMurphyPoly
import Theorems.hex_6a.hex_3d.Thm_Formalism_CohomologicalDescent_Symmetrization_eval_jucysMurphyPoly_eq_product
import Theorems.hex_c7.hex_2c.Thm_Formalism_CohomologicalDescent_Symmetrization_evalAtCentral_C
import Theorems.hex_d3.hex_2a.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_C_permSecond_jucysMurphyPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (h1 : SymCommAbstract) (h2 : JMCommAbstract) : AAComm := by
  intro k R P M _ _ _ _ _ _ EM hEM n σ
  have hY := commute_C_permSecond_jucysMurphyPoly h1 h2 k R P M EM hEM n σ
  have hX : Commute (C (permX k σ)) (AApoly k EM n : (Module.End k (Tens R P M n))[X]) :=
    commute_C_jucysMurphyPoly k EM _ (commute_jucysMurphy_of_commute k EM _ (fun a b => permFirst_commute_onModule k σ _)
      (fun j a b => permFirst_commute_unitSecond k σ j a b))
  have hP : Commute (C (perm k σ)) (AApoly k EM n : (Module.End k (Tens R P M n))[X]) := by
    rw [permTensor_eq_permSecond_mul_permFirst, C_mul]
    exact hY.mul_left hX
  refine ⟨hY, hP, fun t => ⟨?_, ?_⟩⟩
  · have := hY.map (evalAtCentral k t)
    rwa [evalAtCentral_C, eval_jucysMurphyPoly_eq_product] at this
  · have := hP.map (evalAtCentral k t)
    rwa [evalAtCentral_C, eval_jucysMurphyPoly_eq_product] at this
end Formalism.CohomologicalDescent.Symmetrization
