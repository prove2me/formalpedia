-- Prove2me | Definitions.hex_aa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigRestrictionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigRestrictionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T15:02:52.152564+00:00
-- url     : https://prove2.me/theorems/aaaae500-5b98-5a12-bb23-63c3989094a5
-- title:
--   Seesaw Triple Config Restriction Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Triple Config Restriction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTripleConfigRestrictionStatement.lean

import Mathlib
import Definitions.hex_bf.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigRestriction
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
open scoped Classical


