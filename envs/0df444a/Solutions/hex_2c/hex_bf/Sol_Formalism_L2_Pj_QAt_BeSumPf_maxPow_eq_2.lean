-- Prove2me | solution 2 for Formalism.L2.Pj.QAt.BeSumPf.maxPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:11.364631+00:00
-- url     : https://prove2.me/submissions/4fee085d-4c36-4d24-b935-2bf9fe3f229f

import Definitions.hex_9a.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumStatement
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain
open Formalism.L2.Pj.QAt.BeSumPf
variable {K : Type} [Field K] [NumberField K]
theorem solution (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) :
    v.maxPowDividing I = v.asIdeal ^ vla v I := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
