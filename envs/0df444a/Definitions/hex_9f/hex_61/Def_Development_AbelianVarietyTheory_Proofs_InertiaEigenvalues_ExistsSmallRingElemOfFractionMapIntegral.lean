-- Prove2me | Definitions.hex_9f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallRingElemOfFractionMapIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallRingElemOfFractionMapIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:08:26.576395+00:00
-- url     : https://prove2.me/theorems/9f617ffa-62b8-5f07-9e9f-a65a9b955759
-- title:
--   Exists Small Ring Elem Of Fraction Map Integral
-- statement:
--   Definitions and structural lemmas for Exists Small Ring Elem Of Fraction Map Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmallRingElemOfFractionMapIntegral.lean

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_91.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemDecIsFrob
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryPlaceFamilyAtLevelMono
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
namespace GlobalTheory.TwInputs.HEig
open GlobalTheory.Triple GlobalTheory.EigTie
end GlobalTheory.TwInputs.HEig
namespace GlobalTheory.TwInputs.HEig
open GlobalTheory.Triple GlobalTheory.EigTie
end GlobalTheory.TwInputs.HEig
namespace GlobalTheory.TwInputs.HEig
open GlobalTheory.Triple GlobalTheory.EigTie
end GlobalTheory.TwInputs.HEig
namespace GlobalTheory.TwInputs.HEig
open GlobalTheory.Triple GlobalTheory.EigTie
end GlobalTheory.TwInputs.HEig


