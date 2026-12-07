-- Prove2me | Definitions.hex_dc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSchwartzFamilyMemSpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSchwartzFamilyMemSpaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:24.194491+00:00
-- url     : https://prove2.me/theorems/dc8234c6-8b96-57c2-96da-76c36222bd7d
-- title:
--   Integral Schwartz Family Mem Space Statement
-- statement:
--   Definitions and structural lemmas for Integral Schwartz Family Mem Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSchwartzFamilyMemSpaceStatement.lean

import Mathlib
import Definitions.hex_e0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSchwartzFamilyMemSpace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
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
open Classical


