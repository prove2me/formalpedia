-- Prove2me | solution 1 for GlobalTheory.T.chainSteps_levelCharacter_conditions_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:45.409937+00:00
-- url     : https://prove2.me/submissions/b1a3a060-9852-46cb-b479-cf2ee4657aca

import Mathlib
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsLevelCharacterConditionsHold
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_83.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsLevelCharacterConditionsHoldStatement
import Theorems.hex_ca.hex_ed.Thm_GlobalTheory_Chain_SourceLaw_lawsOK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → IsInfFam R.θ → R.chain_ωY → R.chain_ωX → R.chain_vY → R.chain_vX → LawsOK R := by
  first | exact @GlobalTheory.Chain.SourceLaw.lawsOK | exact GlobalTheory.Chain.SourceLaw.lawsOK | (intros; apply GlobalTheory.Chain.SourceLaw.lawsOK <;> assumption)
end _root_.GlobalTheory.T
