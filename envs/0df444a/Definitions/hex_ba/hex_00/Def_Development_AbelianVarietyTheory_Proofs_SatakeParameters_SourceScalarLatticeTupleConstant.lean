-- Prove2me | Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SourceScalarLatticeTupleConstant
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SourceScalarLatticeTupleConstant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T10:49:20.111564+00:00
-- url     : https://prove2.me/theorems/ba008d3d-2fb5-5ecc-9a8a-9bb821de9574
-- title:
--   Source Scalar Lattice Tuple Constant
-- statement:
--   Definitions and structural lemmas for Source Scalar Lattice Tuple Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SourceScalarLatticeTupleConstant.lean

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_d4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChangedFrameRationalUnitaryStatement
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterDetRationalIsometryStatement
import Definitions.hex_2d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetRationalUnitaryOrthonormalChangeMatricesStatement
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteModelStageWeightsEqChainWeightsStatement
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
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
namespace GlobalTheory.TwV.DelA
end GlobalTheory.TwV.DelA


