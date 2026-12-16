-- Prove2me | Definitions.hex_a1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdeleGeneratesPolarisationIdealConjPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdeleGeneratesPolarisationIdealConjPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:00:44.634889+00:00
-- url     : https://prove2.me/theorems/a177cd14-274c-5ce3-a20c-f1fd0d7c900c
-- title:
--   Exists Idele Generates Polarisation Ideal Conj Places
-- statement:
--   Definitions and structural lemmas for Exists Idele Generates Polarisation Ideal Conj Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdeleGeneratesPolarisationIdealConjPlaces.lean

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_3b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftedTensorLatticePartMemLiftGroupPoints
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleFrameAdjointMatrixHalfIdempotentSmulStatement
import Definitions.hex_fa.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleFrameAdjointIntegralIffDualLatticeStatement
import Definitions.hex_a0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalScalarPrimeToConjPolarisationLatticeStatement
import Definitions.hex_02.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseOnConjugateHalfStatement
import Definitions.hex_b6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IncASmulMemAdelicCompletionMatrixGroupStatement
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPrimesSquarefreeConjugateIdealProdStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LiftLevel
end GlobalTheory.LiftLevel
end


