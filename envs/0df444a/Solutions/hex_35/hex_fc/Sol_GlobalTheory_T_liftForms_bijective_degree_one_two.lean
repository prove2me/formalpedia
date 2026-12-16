-- Prove2me | solution 1 for GlobalTheory.T.liftForms_bijective_degree_one_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:30:53.52834+00:00
-- url     : https://prove2.me/submissions/18d433a6-4029-4763-8aca-bd721dccebc6

import Mathlib
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsBijectiveDegreeOneTwo
import Mathlib
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedPre
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsBijectiveDegreeOneTwoStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_PDForm_lift_forms_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Data) (Λ : Lift D) (U : AffOp D.X), Function.Bijective (fun ω : Ω[Sec D.s U.unop.1⁄D.R] ↦ (Submodule.Quotient.mk ((Λ.semi U).m1 ω) : K1 D.R (Λ.L.obj U).δ)) ∧ Function.Bijective (fun x : Om D.R (Sec D.s U.unop.1) 2 ↦ (Submodule.Quotient.mk ((Λ.semi U).mOm 2 x) : K D.R (Λ.L.obj U).δ 2)) := by
  first | exact @GlobalTheory.PDForm.lift_forms_bij | exact GlobalTheory.PDForm.lift_forms_bij | (intros; apply GlobalTheory.PDForm.lift_forms_bij <;> assumption)
end _root_.GlobalTheory.T
