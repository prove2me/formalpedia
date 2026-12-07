-- Prove2me | Definitions.hex_ca.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarQuotient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:44:40.545662+00:00
-- url     : https://prove2.me/theorems/ca09ae97-4568-5d2c-9ff4-b8eb54eb7588
-- title:
--   Local Stabilizer Haar Quotient
-- statement:
--   Definitions and structural lemmas for Local Stabilizer Haar Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerHaarQuotient.lean

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_7a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCubeVanishesStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompactStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
namespace GlobalTheory.ThK.LemF.QuotInv.UnipInv
end GlobalTheory.ThK.LemF.QuotInv.UnipInv


