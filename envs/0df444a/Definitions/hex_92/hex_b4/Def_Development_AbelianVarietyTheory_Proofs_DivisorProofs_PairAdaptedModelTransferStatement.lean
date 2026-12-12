-- Prove2me | Definitions.hex_92.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedModelTransferStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedModelTransferStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:51:49.177416+00:00
-- url     : https://prove2.me/theorems/92b4d5d0-8ac9-5ff1-8007-408ce36435b6
-- title:
--   Pair Adapted Model Transfer Statement
-- statement:
--   Definitions and structural lemmas for Pair Adapted Model Transfer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedModelTransferStatement.lean

import Mathlib
import Definitions.hex_a7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedModelTransfer
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


