-- Prove2me | Definitions.hex_0e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepOrbitAtBadPlaceEqCongruenceTranslateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepOrbitAtBadPlaceEqCongruenceTranslateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:09.981216+00:00
-- url     : https://prove2.me/theorems/0e770344-8fea-50c6-9e53-be8c4b1b91b1
-- title:
--   Bessel Step Orbit At Bad Place Eq Congruence Translate Statement
-- statement:
--   Definitions and structural lemmas for Bessel Step Orbit At Bad Place Eq Congruence Translate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselStepOrbitAtBadPlaceEqCongruenceTranslateStatement.lean

import Mathlib
import Definitions.hex_38.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepOrbitAtBadPlaceEqCongruenceTranslate
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin


