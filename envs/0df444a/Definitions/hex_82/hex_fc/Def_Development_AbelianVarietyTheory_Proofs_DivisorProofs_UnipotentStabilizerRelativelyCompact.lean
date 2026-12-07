-- Prove2me | Definitions.hex_82.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:44:25.512199+00:00
-- url     : https://prove2.me/theorems/82fc3ee4-a40b-5e5f-b051-628e02b3fc5b
-- title:
--   Unipotent Stabilizer Relatively Compact
-- statement:
--   Definitions and structural lemmas for Unipotent Stabilizer Relatively Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerRelativelyCompact.lean

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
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
namespace GlobalTheory.ThK.LemF.QuotInv.PowSet
end GlobalTheory.ThK.LemF.QuotInv.PowSet


