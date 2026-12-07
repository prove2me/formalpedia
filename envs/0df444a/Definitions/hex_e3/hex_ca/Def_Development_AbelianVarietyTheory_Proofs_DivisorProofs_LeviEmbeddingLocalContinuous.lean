-- Prove2me | Definitions.hex_e3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalContinuous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:03.3905+00:00
-- url     : https://prove2.me/theorems/e3ca0564-4d92-56ff-ae08-cfbb9b2033a9
-- title:
--   Levi Embedding Local Continuous
-- statement:
--   Definitions and structural lemmas for Levi Embedding Local Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalContinuous.lean

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_62.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompactStatement
import Definitions.hex_09.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurableStatement
import Definitions.hex_63.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectHaarMeasureProductStatement
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpacesBorelPolishStatement
import Definitions.hex_a4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdeleStatement
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdeleStatement
import Definitions.hex_3a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.LemF.QuotInv
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
end GlobalTheory.ThK.LemF.QuotInv
end


