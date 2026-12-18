-- Prove2me | Definitions.hex_21.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegralStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:02:54.869131+00:00
-- url     : https://prove2.me/theorems/21be8ea0-cf2d-57f5-afb9-1f45be57b338
-- title:
--   Config BLocal Part Integral Statement
-- statement:
--   Definitions and structural lemmas for Config BLocal Part Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartIntegralStatement.lean

import Mathlib
import Definitions.hex_1a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegral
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


