-- Prove2me | Definitions.hex_09.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartThetaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T11:56:00.256865+00:00
-- url     : https://prove2.me/theorems/096fe457-77ee-5080-bba1-46ef060584f6
-- title:
--   Config ALocal Part Theta Statement
-- statement:
--   Definitions and structural lemmas for Config ALocal Part Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartThetaStatement.lean

import Mathlib
import Definitions.hex_95.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartTheta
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


