-- Prove2me | solution 1 for P2M_UpperTheory_V_Cm_carrierEq___efe89863ba7b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:36:54.374142+00:00
-- url     : https://prove2.me/submissions/5051c918-5ab8-4edd-b3e7-95b035db940a

import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_81.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CmBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
open Fb (Stab)
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (π : CuspSub E a) (k : GL (Fin a) (Af E)) (ψ : carrier π) :
    carrierEq π ((toModule π).τ k ψ) = π.op (.fin k) (carrierEq π ψ) := Subtype.ext (ofCusp_τ k ψ.1)
end UpperTheory.V.Cm
