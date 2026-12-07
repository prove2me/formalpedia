-- Prove2me | Definitions.hex_ce.hex_09.Def_Development_AutomorphicArithmetic_DivisorFrames_ModelEmbeddingGoodCompat
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ModelEmbeddingGoodCompat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:28:22.882354+00:00
-- url     : https://prove2.me/theorems/ce093bd5-de0c-55b3-bef6-4e138e06700f
-- title:
--   Model Embedding Good Compat
-- statement:
--   Definitions and structural lemmas for Model Embedding Good Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ModelEmbeddingGoodCompat.lean

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_f0.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_SchrodingerFunctionalEqZero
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
open scoped Classical


