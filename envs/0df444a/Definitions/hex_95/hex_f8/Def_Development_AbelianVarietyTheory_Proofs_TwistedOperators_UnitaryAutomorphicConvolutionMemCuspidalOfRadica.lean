-- Prove2me | Definitions.hex_95.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadica
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadica
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:43:13.233904+00:00
-- url     : https://prove2.me/theorems/95f8eef4-db54-58b6-aa66-7dda2e397d85
-- title:
--   Unitary Automorphic Convolution Mem Cuspidal Of Radica
-- statement:
--   Definitions and structural lemmas for Unitary Automorphic Convolution Mem Cuspidal Of Radica, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAutomorphicConvolutionMemCuspidalOfRadica.lean

import Mathlib
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_7a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulEqZeroOfCosetIntegralEqZeroStatement
import Definitions.hex_43.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstantTermLocallyIntegrableStatement
import Definitions.hex_28.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightRegularOperatorRepresentedContinuousStatement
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
namespace GlobalTheory.RopCusp
end GlobalTheory.RopCusp


