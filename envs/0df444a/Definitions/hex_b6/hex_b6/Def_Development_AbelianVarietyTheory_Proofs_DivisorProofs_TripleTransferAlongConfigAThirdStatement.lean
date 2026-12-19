-- Prove2me | Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAThirdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAThirdStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T13:11:55.124377+00:00
-- url     : https://prove2.me/theorems/b6b6b89a-9ef6-58bd-ba0d-966d0b21acee
-- title:
--   Triple Transfer Along Config AThird Statement
-- statement:
--   Definitions and structural lemmas for Triple Transfer Along Config AThird Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferAlongConfigAThirdStatement.lean

import Mathlib
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAThird
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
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
open Classical


