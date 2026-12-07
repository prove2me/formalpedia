-- Prove2me | Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:32:50.280376+00:00
-- url     : https://prove2.me/theorems/1056a09b-06c1-5855-8b2a-ad754edb1684
-- title:
--   Config BLocal Part Place Statement
-- statement:
--   Definitions and structural lemmas for Config BLocal Part Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartPlaceStatement.lean

import Mathlib
import Definitions.hex_a4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlace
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


