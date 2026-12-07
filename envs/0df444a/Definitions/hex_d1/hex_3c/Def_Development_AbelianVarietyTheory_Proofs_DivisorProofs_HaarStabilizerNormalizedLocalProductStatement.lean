-- Prove2me | Definitions.hex_d1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:29.897287+00:00
-- url     : https://prove2.me/theorems/d13cf692-e090-54fa-8f7f-802af6bb10a6
-- title:
--   Haar Stabilizer Normalized Local Product Statement
-- statement:
--   Definitions and structural lemmas for Haar Stabilizer Normalized Local Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerNormalizedLocalProductStatement.lean

import Mathlib
import Definitions.hex_a9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProduct
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)


