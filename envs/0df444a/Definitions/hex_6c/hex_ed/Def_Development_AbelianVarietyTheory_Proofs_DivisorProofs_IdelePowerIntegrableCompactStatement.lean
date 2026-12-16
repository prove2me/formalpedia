-- Prove2me | Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompactStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompactStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:10:41.526502+00:00
-- url     : https://prove2.me/theorems/6cedd72a-a0e3-55d2-b42f-e3056bb353db
-- title:
--   Idele Power Integrable Compact Statement
-- statement:
--   Definitions and structural lemmas for Idele Power Integrable Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelePowerIntegrableCompactStatement.lean

import Mathlib
import Definitions.hex_c4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompact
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


