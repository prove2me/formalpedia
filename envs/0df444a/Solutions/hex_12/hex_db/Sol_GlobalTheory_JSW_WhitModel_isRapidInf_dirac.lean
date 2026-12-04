-- Prove2me | solution 1 for GlobalTheory.JSW.WhitModel.isRapidInf_dirac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:31:56.968338+00:00
-- url     : https://prove2.me/submissions/2e9d7398-9b94-4ed2-a00f-9a7b11b55983

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.WhitModel
open GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.JSW.WhitModel
theorem _root_.solution (c : ℂ) (y : GL (Fin a) (Cinf E)) :
    IsRapidInf (Measure.dirac ()) (fun _ => c) (fun _ : Unit => y) :=
  ⟨measurable_const, measurable_const, fun _ => integrable_const _⟩
end GlobalTheory.JSW.WhitModel
