-- Prove2me | Definitions.hex_eb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartIntegralStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:57:20.32533+00:00
-- url     : https://prove2.me/theorems/ebd62500-3346-5d6a-9ff3-98793d82abbe
-- title:
--   Config ALocal Part Integral Statement
-- statement:
--   Definitions and structural lemmas for Config ALocal Part Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartIntegralStatement.lean

import Mathlib
import Definitions.hex_0c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartIntegral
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


