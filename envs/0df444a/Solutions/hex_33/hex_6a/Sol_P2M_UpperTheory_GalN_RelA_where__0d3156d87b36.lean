-- Prove2me | solution 1 for P2M_UpperTheory_GalN_RelA_where__0d3156d87b36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:49.29415+00:00
-- url     : https://prove2.me/submissions/01d783bd-9914-4df0-bf88-e31950106bc8

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace RelA
theorem _root_.solution {w : PlE H} {x y : A.LP w} (h : _root_.UpperTheory.GalN.RelA N A x y) (m : A.mono0 y) : UpperTheory.Lit.Car.RelA N A x y :=
  ⟨h.dim, h.mono, fun k => h.ine ⟨m, k⟩⟩
end RelA
end UpperTheory.GalN
