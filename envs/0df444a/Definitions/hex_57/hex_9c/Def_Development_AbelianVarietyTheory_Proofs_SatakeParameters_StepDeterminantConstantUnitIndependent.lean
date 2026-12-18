-- Prove2me | Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepDeterminantConstantUnitIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepDeterminantConstantUnitIndependent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:28:33.882333+00:00
-- url     : https://prove2.me/theorems/579c69ee-95fd-5c2c-b937-873ec6de4073
-- title:
--   Step Determinant Constant Unit Independent
-- statement:
--   Definitions and structural lemmas for Step Determinant Constant Unit Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepDeterminantConstantUnitIndependent.lean

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_db.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteChartBasisOrthonormalLevelIndependent
import Definitions.hex_09.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChartBasisDetNormOneStatement
import Definitions.hex_a5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormDerivationGeneratorsEqOneAtSiteStatement
import Definitions.hex_2d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetRationalUnitaryOrthonormalChangeMatricesStatement
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSiteCoordinateScaleEqOneStatement
import Definitions.hex_cf.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmTypeEmbeddingsNormOneEqOneStatement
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


