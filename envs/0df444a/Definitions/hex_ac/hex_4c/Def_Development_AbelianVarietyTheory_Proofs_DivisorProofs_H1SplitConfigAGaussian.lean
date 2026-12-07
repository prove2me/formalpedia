-- Prove2me | Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAGaussian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAGaussian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:44:19.050677+00:00
-- url     : https://prove2.me/theorems/ac4c098f-3c01-512f-b183-e828d58d905d
-- title:
--   H1 Split Config AGaussian
-- statement:
--   Definitions and structural lemmas for H1 Split Config AGaussian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigAGaussian.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
import Definitions.hex_8d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescentStatement
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineDerivativeExistsStatement
import Definitions.hex_75.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieDerivativePolynomialFockSeesawStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IndLine
end GlobalTheory.IndLine


