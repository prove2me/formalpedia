-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.InfCut.piIso_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:05.798871+00:00
-- url     : https://prove2.me/submissions/76a43f27-8fb6-4f4a-8d69-032ec2a5d443

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
theorem solution (u : D.what₂.Word) (s : X.B.I.Ginf) (hs : s ∈ X.SinfU u) :
    ((piIso X u s hs).toContinuousLinearEquiv : X.Vpi u →L[ℂ] X.Vpi u) = X.piU u s := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
