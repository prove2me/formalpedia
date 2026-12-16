-- Prove2me | Definitions.hex_dd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisLinearOrbitalIntegralDescent
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisLinearOrbitalIntegralDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:15:09.298506+00:00
-- url     : https://prove2.me/theorems/dd6261ba-7173-5f84-b452-00009047483b
-- title:
--   Jacquet Rallis Linear Orbital Integral Descent
-- statement:
--   Definitions and structural lemmas for Jacquet Rallis Linear Orbital Integral Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisLinearOrbitalIntegralDescent.lean

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_b1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisTransferFactorLinearDescentPointOneStatement
import Definitions.hex_5b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCutoffFunctionTorusGLStatement
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantCompactSupportJacquetRallisDescStatement
import Definitions.hex_25.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrbitalIntegralLinearDescentCutoffStatement
import Definitions.hex_ef.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialFourierGlOrbitEqFourierEtaleKProdStatement
import Definitions.hex_78.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearDescentPartialFourierEqFourierDescentStatement
import Definitions.hex_9c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantCompactSupportPartialFourierGLBStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
namespace GlobalTheory.JR.LinDesc
end GlobalTheory.JR.LinDesc


