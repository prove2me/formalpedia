-- Prove2me | Definitions.hex_c5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitMulSourceScalarEqNextLevelScalar
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitMulSourceScalarEqNextLevelScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T11:14:25.448397+00:00
-- url     : https://prove2.me/theorems/c519238b-2f03-5d49-909c-b01b9db8efff
-- title:
--   Unit Mul Source Scalar Eq Next Level Scalar
-- statement:
--   Definitions and structural lemmas for Unit Mul Source Scalar Eq Next Level Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitMulSourceScalarEqNextLevelScalar.lean

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScalInvFrame
import Definitions.hex_d4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChangedFrameRationalUnitaryStatement
import Definitions.hex_ae.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosTieAt
import Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SourceScalarLatticeTupleConstantStatement
import Definitions.hex_78.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepDeterminantConstantUnitIndependentStatement
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar


