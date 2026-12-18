-- Prove2me | Definitions.hex_6e.hex_e9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_AutomorphicFormIffRationalLevelLaw
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_AutomorphicFormIffRationalLevelLaw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T09:40:14.378974+00:00
-- url     : https://prove2.me/theorems/6ee91246-f0b1-5cf1-86f4-ede020f264de
-- title:
--   Automorphic Form Iff Rational Level Law
-- statement:
--   Definitions and structural lemmas for Automorphic Form Iff Rational Level Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/AutomorphicFormIffRationalLevelLaw.lean

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_ed.hex_e6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LevSIffLevGAndLevChiEq
import Definitions.hex_4c.hex_8a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LevEnvLevelSubgroupLeLevJAndCharacterEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.PlaceRead
open GlobalTheory.HeightCounting.Up (PrN)


