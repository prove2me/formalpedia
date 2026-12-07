-- Prove2me | Definitions.hex_d0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingModelsCompatibleEval
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingModelsCompatibleEval
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:34:13.830416+00:00
-- url     : https://prove2.me/theorems/d0e16864-ad4c-5997-bd12-f68814d03a88
-- title:
--   Embedding Models Compatible Eval
-- statement:
--   Definitions and structural lemmas for Embedding Models Compatible Eval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingModelsCompatibleEval.lean

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairLoc
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
namespace GlobalTheory.ThK.EvLocParts
end GlobalTheory.ThK.EvLocParts
end


