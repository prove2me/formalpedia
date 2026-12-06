-- Prove2me | Definitions.hex_26.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionRealPointFockVectorsScalarColumnAction
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionRealPointFockVectorsScalarColumnAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:11:31.523214+00:00
-- url     : https://prove2.me/theorems/26305fc0-1e97-52db-b942-2268b89a9666
-- title:
--   Weil Action Real Point Fock Vectors Scalar Column Action
-- statement:
--   Definitions and structural lemmas for Weil Action Real Point Fock Vectors Scalar Column Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionRealPointFockVectorsScalarColumnAction.lean

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_07.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeries
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_c5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormRationality
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_a1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestFunctionOfFockVacuumThetaFunction
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionTranslatesThetaByUnitScalar
import Definitions.hex_50.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectors
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Ker.RealColAct
open GlobalTheory.Ker.ColChange
end GlobalTheory.Ker.RealColAct
end


