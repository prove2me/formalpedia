-- Prove2me | Definitions.hex_90.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTriplePairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTriplePairStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T11:58:34.346621+00:00
-- url     : https://prove2.me/theorems/9081cdb1-7b69-510b-9e0d-52d00f97d247
-- title:
--   Config BLevi Triple Pair Statement
-- statement:
--   Definitions and structural lemmas for Config BLevi Triple Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLeviTriplePairStatement.lean

import Mathlib
import Definitions.hex_6a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTriplePair
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


