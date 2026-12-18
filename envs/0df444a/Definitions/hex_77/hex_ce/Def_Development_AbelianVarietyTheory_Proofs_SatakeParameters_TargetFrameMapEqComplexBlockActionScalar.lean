-- Prove2me | Definitions.hex_77.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TargetFrameMapEqComplexBlockActionScalar
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TargetFrameMapEqComplexBlockActionScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:24:46.475486+00:00
-- url     : https://prove2.me/theorems/77ce4410-bf46-5c5e-8d70-e35ed063ff42
-- title:
--   Target Frame Map Eq Complex Block Action Scalar
-- statement:
--   Definitions and structural lemmas for Target Frame Map Eq Complex Block Action Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TargetFrameMapEqComplexBlockActionScalar.lean

import Mathlib
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_c4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryBlockMatricesReadInPlaceFieldStatement
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevelsStatement
import Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneousStatement
import Definitions.hex_40.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearChoiceEqRealisingPolynomialStatement
import Definitions.hex_9a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevelStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_e1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleFrameScalarOddPositionsDetStatement
import Definitions.hex_b6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvenFrameBlockScalingHomogeneousPolynomialStatement
import Definitions.hex_8e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexBlockActionInvReadAsSubstitutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar


