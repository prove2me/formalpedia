-- Prove2me | Definitions.hex_54.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBTriplesReconfigurationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBTriplesReconfigurationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:13:22.896872+00:00
-- url     : https://prove2.me/theorems/545cb96e-6fdf-5181-98d5-17737ae28dd9
-- title:
--   Configuration BTriples Reconfiguration Statement
-- statement:
--   Definitions and structural lemmas for Configuration BTriples Reconfiguration Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBTriplesReconfigurationStatement.lean

import Mathlib
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBTriplesReconfiguration
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)


