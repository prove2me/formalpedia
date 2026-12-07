-- Prove2me | Definitions.hex_86.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairLocalFinitePlacesProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairLocalFinitePlacesProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:56:59.731861+00:00
-- url     : https://prove2.me/theorems/869101b2-d2e1-5dde-9dd6-36a1ba3b4b84
-- title:
--   Pair Local Finite Places Product Statement
-- statement:
--   Definitions and structural lemmas for Pair Local Finite Places Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairLocalFinitePlacesProductStatement.lean

import Mathlib
import Definitions.hex_70.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairLocalFinitePlacesProduct
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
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


