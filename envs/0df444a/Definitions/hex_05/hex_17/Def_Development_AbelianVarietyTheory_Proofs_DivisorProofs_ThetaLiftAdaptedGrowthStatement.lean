-- Prove2me | Definitions.hex_05.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedGrowthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedGrowthStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:49:29.410914+00:00
-- url     : https://prove2.me/theorems/05177cee-3934-573c-889d-17727072ed22
-- title:
--   Theta Lift Adapted Growth Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Adapted Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftAdaptedGrowthStatement.lean

import Mathlib
import Definitions.hex_f7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedGrowth
import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)


