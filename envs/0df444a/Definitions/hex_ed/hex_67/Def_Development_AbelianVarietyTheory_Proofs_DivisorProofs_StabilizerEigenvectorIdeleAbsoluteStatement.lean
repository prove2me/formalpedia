-- Prove2me | Definitions.hex_ed.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsoluteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsoluteStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:04.62639+00:00
-- url     : https://prove2.me/theorems/ed6705d3-0be6-5b23-8d0e-227d906bcf48
-- title:
--   Stabilizer Eigenvector Idele Absolute Statement
-- statement:
--   Definitions and structural lemmas for Stabilizer Eigenvector Idele Absolute Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEigenvectorIdeleAbsoluteStatement.lean

import Mathlib
import Definitions.hex_60.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsolute
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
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


