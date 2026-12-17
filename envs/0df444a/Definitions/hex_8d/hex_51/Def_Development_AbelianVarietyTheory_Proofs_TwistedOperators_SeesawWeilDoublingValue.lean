-- Prove2me | Definitions.hex_8d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilDoublingValue
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilDoublingValue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:07:36.774203+00:00
-- url     : https://prove2.me/theorems/8d51236a-13fb-58bd-8822-bdc095661ff4
-- title:
--   Seesaw Weil Doubling Value
-- statement:
--   Definitions and structural lemmas for Seesaw Weil Doubling Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilDoublingValue.lean

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_65.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilTripleNormStatement
import Definitions.hex_0d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLineOperatorPolynomial
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionLineOperatorSumStatement
import Definitions.hex_c9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTransformDarbouxModelLinearInjective
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.TripleAssembly
end GlobalTheory.TripleAssembly
end


