-- Prove2me | Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigASecondStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigASecondStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T12:44:59.181658+00:00
-- url     : https://prove2.me/theorems/a93e1fdc-117d-5ed6-9ec3-9a92ba901317
-- title:
--   Triple Transfer Along Config ASecond Statement
-- statement:
--   Definitions and structural lemmas for Triple Transfer Along Config ASecond Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferAlongConfigASecondStatement.lean

import Mathlib
import Definitions.hex_34.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigASecond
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


