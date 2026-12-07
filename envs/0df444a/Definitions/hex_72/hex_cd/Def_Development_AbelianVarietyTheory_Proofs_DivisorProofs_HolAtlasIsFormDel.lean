-- Prove2me | Definitions.hex_72.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:28:04.7335+00:00
-- url     : https://prove2.me/theorems/72cd5f81-0a76-5b55-97b7-bf7cd95e993e
-- title:
--   Hol Atlas Is Form Del
-- statement:
--   Definitions and structural lemmas for Hol Atlas Is Form Del, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDel.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_6c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelOperatorAtSumSmulLeibnizStatement
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDifferentialOneFormCompHolomorphicStatement
import Definitions.hex_40.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderivStatement
import Definitions.hex_c8.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelPullbackFderivFormEqZeroStatement
import Definitions.hex_92.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelLocReprContDiffOnTargetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CxForm.DelForm
open GlobalTheory.CxForm
variable {n : ℕ}
variable {M : Type} [TopologicalSpace M] {A : HolAtlas M n}
end GlobalTheory.CxForm.DelForm


