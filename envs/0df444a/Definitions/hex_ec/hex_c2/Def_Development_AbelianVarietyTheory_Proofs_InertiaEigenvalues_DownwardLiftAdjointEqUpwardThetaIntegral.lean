-- Prove2me | Definitions.hex_ec.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardLiftAdjointEqUpwardThetaIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardLiftAdjointEqUpwardThetaIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:32.426261+00:00
-- url     : https://prove2.me/theorems/ecc2f8a3-a281-5676-b033-d1fc95b53ff7
-- title:
--   Downward Lift Adjoint Eq Upward Theta Integral
-- statement:
--   Definitions and structural lemmas for Downward Lift Adjoint Eq Upward Theta Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DownwardLiftAdjointEqUpwardThetaIntegral.lean

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_33.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointFormulaOfKernel
import Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeterssonIntegralFormulaStatement
import Definitions.hex_89.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerProductIntegralFormulaStatement
import Definitions.hex_fa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointPairingUnfoldingDownwardLiftStatement
import Definitions.hex_61.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpwardVectorLiftMemRangeCoefficientExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.AdjUp
namespace GlobalTheory.AdjUp
end GlobalTheory.AdjUp


