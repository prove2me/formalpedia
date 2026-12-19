-- Prove2me | Definitions.hex_0b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:37:25.699575+00:00
-- url     : https://prove2.me/theorems/0bfd9266-e65b-5ef0-af4d-f22adbcbf579
-- title:
--   Triple Transfer Along Config AStatement
-- statement:
--   Definitions and structural lemmas for Triple Transfer Along Config AStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferAlongConfigAStatement.lean

import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigA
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


