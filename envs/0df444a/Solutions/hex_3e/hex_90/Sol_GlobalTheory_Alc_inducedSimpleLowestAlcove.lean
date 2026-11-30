-- Prove2me | solution 1 for GlobalTheory.Alc.inducedSimpleLowestAlcove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:26:30.645573+00:00
-- url     : https://prove2.me/submissions/b57537b8-c0c6-4bb0-b858-169fc6eee196

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsRowOperatorStableDualWeylAndGLSubmodulesStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HighestWeightVectorMemOfLtStableDualWeylStatement
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_d7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylModuleSimpleClosedLowestAlcove
import Theorems.hex_7e.hex_69.Thm_GlobalTheory_Alc_natW_alcove_bound
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_4b.hex_9b.Thm_Formalism_BasicNotions_factNatW
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_ab.hex_65.Thm_GlobalTheory_Alc_good_top_bot
import Theorems.hex_8d.hex_e8.Thm_GlobalTheory_T_highestWeightVector_mem_of_lt_stable_dualWeyl
import Theorems.hex_10.hex_fa.Thm_GlobalTheory_T_isRowOperatorStable_dualWeyl_and_GLSubmodules


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc
namespace GlobalTheory.Alc
theorem _root_.solution : GlobalTheory.Published.InducedSimpleLowestAlcove := by
  intro p hp k _ _ N lam hl
  have hN := factNatW N lam
  have hne : nablaSq k N lam ≠ ⊥ := by
    intro h
    have hm : hw k le_rfl lam.natW ∈ nablaSq k N lam := hwMem k N N le_rfl _ hN.1
    rw [h, Submodule.mem_bot] at hm
    exact hwNe k N N le_rfl _ hm
  refine ⟨hne, fun M hM hG => ?_⟩
  by_contra hc
  push_neg at hc
  have key := GlobalTheory.T.highestWeightVector_mem_of_lt_stable_dualWeyl p hp k N lam.natW hN.1 (natW_alcove_bound p N lam hl)
  have good := GlobalTheory.T.isRowOperatorStable_dualWeyl_and_GLSubmodules k N lam
  have h1 := (key ⊥ M (good_top_bot k N N).2 (good.2 M hG) (bot_lt_iff_ne_bot.2 hc.1) hM).1
  have h2 := (key M (nablaSq k N lam) (good.2 M hG) good.1 (lt_of_le_of_ne hM hc.2) le_rfl).2
  exact h2 h1
end GlobalTheory.Alc
