-- Prove2me | Definitions.hex_a9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedEqDiagonalLagrangianThetaIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedEqDiagonalLagrangianThetaIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:31.714119+00:00
-- url     : https://prove2.me/theorems/a92cd418-7307-5fe7-9078-1f53b260d19f
-- title:
--   Exists Admitted Eq Diagonal Lagrangian Theta Integral
-- statement:
--   Definitions and structural lemmas for Exists Admitted Eq Diagonal Lagrangian Theta Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdmittedEqDiagonalLagrangianThetaIntegral.lean

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformAdelicSchwartz
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_c1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatricesDiscreteCocompactAdelicMatrixSpa
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
namespace GlobalTheory.LagrThetaAdm
open GlobalTheory.ThetaTrCont
open scoped Classical
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
end GlobalTheory.LagrThetaAdm
namespace GlobalTheory.LagrThetaAdm
open GlobalTheory.ThetaTrCont
open scoped Classical
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ] [Invertible (2 : AdeleRing (𝓞 F) F)]
end GlobalTheory.LagrThetaAdm
namespace GlobalTheory.LagrThetaAdm
open GlobalTheory.ThetaTrCont GlobalTheory.WeilSchrodinger
open scoped Classical
end GlobalTheory.LagrThetaAdm
end


