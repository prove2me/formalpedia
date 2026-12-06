-- Prove2me | Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistSecondStepKeptWithLocalisations
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistSecondStepKeptWithLocalisations
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:20:51.47279+00:00
-- url     : https://prove2.me/theorems/98f24ad5-5cf5-5a72-bc81-74fc24e996d1
-- title:
--   Twist Second Step Kept With Localisations
-- statement:
--   Definitions and structural lemmas for Twist Second Step Kept With Localisations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistSecondStepKeptWithLocalisations.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.FitTw
noncomputable section
namespace GlobalTheory.TwInputs.SideBLoc
end GlobalTheory.TwInputs.SideBLoc
end


