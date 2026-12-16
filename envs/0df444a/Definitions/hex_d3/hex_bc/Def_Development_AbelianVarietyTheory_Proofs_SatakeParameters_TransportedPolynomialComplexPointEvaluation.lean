-- Prove2me | Definitions.hex_d3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedPolynomialComplexPointEvaluation
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedPolynomialComplexPointEvaluation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:04.751792+00:00
-- url     : https://prove2.me/theorems/d3bc711f-e579-5ca0-9470-9f337c466781
-- title:
--   Transported Polynomial Complex Point Evaluation
-- statement:
--   Definitions and structural lemmas for Transported Polynomial Complex Point Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedPolynomialComplexPointEvaluation.lean

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Definitions.hex_78.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZeroStatement
import Definitions.hex_9a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevelStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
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
noncomputable section
namespace GlobalTheory.TwV.DelA
open MvPolynomial
end GlobalTheory.TwV.DelA
end


