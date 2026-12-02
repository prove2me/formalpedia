-- Prove2me | solution 1 for UpperTheory.GalN.TempAt.of_tempered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:38:12.994598+00:00
-- url     : https://prove2.me/submissions/d0e3037e-0de9-469d-a713-3e43c74153a1

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Theorems.hex_ed.hex_a4.Thm_UpperTheory_GalN_OpenB_of_norm_one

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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace TempAt
theorem _root_.solution {a : ℕ} {π : A.CG a} {w : PlE H} (h : A.tempered (A.locG π w)) : TempAt N A π w :=
  ⟨fun _ => h, fun hu α hα => OpenB.of_norm_one (NumberField.HeightOneSpectrum.one_lt_absNorm w)
    ((A.tempered_unr _ hu).1 h α hα)⟩
end TempAt
end UpperTheory.GalN
