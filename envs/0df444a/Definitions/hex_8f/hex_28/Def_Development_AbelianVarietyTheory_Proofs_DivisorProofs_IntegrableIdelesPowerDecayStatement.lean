-- Prove2me | Definitions.hex_8f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecayStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecayStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:27:59.192893+00:00
-- url     : https://prove2.me/theorems/8f2884c7-d8b0-5d5c-b572-164cd5f069d4
-- title:
--   Integrable Ideles Power Decay Statement
-- statement:
--   Definitions and structural lemmas for Integrable Ideles Power Decay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableIdelesPowerDecayStatement.lean

import Mathlib
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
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


