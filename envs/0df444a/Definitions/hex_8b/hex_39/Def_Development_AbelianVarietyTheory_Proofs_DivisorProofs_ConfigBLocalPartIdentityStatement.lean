-- Prove2me | Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentityStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:49:05.529506+00:00
-- url     : https://prove2.me/theorems/8b398169-94c8-5c82-a473-e4c97807217a
-- title:
--   Config BLocal Part Identity Statement
-- statement:
--   Definitions and structural lemmas for Config BLocal Part Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartIdentityStatement.lean

import Mathlib
import Definitions.hex_4a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentity
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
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


