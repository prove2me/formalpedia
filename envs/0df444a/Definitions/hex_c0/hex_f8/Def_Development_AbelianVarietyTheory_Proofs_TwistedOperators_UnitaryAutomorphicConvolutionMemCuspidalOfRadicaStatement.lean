-- Prove2me | Definitions.hex_c0.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadicaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadicaStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:17:02.333876+00:00
-- url     : https://prove2.me/theorems/c0f8c6d0-635c-5480-a7ab-5a48279f2390
-- title:
--   Unitary Automorphic Convolution Mem Cuspidal Of Radica Statement
-- statement:
--   Definitions and structural lemmas for Unitary Automorphic Convolution Mem Cuspidal Of Radica Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAutomorphicConvolutionMemCuspidalOfRadicaStatement.lean

import Mathlib
import Definitions.hex_95.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadica
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed


