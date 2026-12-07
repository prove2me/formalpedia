-- Prove2me | Definitions.hex_de.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstTwistCharactersEqLadicCharactersAllReadingsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstTwistCharactersEqLadicCharactersAllReadingsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:07.653979+00:00
-- url     : https://prove2.me/theorems/deb14eab-1c9c-5479-ad70-48ad3f2341b4
-- title:
--   First Twist Characters Eq Ladic Characters All Readings Statement
-- statement:
--   Definitions and structural lemmas for First Twist Characters Eq Ladic Characters All Readings Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstTwistCharactersEqLadicCharactersAllReadingsStatement.lean

import Mathlib
import Definitions.hex_56.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstTwistCharactersEqLadicCharactersAllReadings
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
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


