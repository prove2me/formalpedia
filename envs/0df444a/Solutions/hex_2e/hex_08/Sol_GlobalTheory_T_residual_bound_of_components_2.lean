-- Prove2me | solution 2 for GlobalTheory.T.residual_bound_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:51:58.202479+00:00
-- url     : https://prove2.me/submissions/b3303ceb-1166-4664-bcb5-be4a090850c9

import Mathlib
import Definitions.hex_38.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfComponents
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfComponentsStatement
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_ResSel_OddBound_residual_bound_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X), (∀ i, StepAB X i) → (∀ i, ChooseH bkP i) → (∀ i s, GalHyp bkP i s → ResBound bkP i s) → ResidualBoundOddPrimes bkP := by
  first | exact @GlobalTheory.ResSel.OddBound.residual_bound_of_parts | exact GlobalTheory.ResSel.OddBound.residual_bound_of_parts | (intros; apply GlobalTheory.ResSel.OddBound.residual_bound_of_parts <;> assumption)
end _root_.GlobalTheory.T
