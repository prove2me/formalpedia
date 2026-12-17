-- Prove2me | Definitions.hex_99.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:24:05.906312+00:00
-- url     : https://prove2.me/theorems/99ddd3cd-a400-5372-9e03-d639606d649c
-- title:
--   Unitary Det Norm One Bis Statement
-- statement:
--   Definitions and structural lemmas for Unitary Det Norm One Bis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDetNormOneBisStatement.lean

import Mathlib
import Definitions.hex_03.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst


