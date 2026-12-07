-- Prove2me | Definitions.hex_53.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianStabilizerNormalizedHaarFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianStabilizerNormalizedHaarFactorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:14:58.875076+00:00
-- url     : https://prove2.me/theorems/53823462-4fe0-5581-885b-f933318b4e70
-- title:
--   Hermitian Stabilizer Normalized Haar Factor Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Stabilizer Normalized Haar Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianStabilizerNormalizedHaarFactorStatement.lean

import Mathlib
import Definitions.hex_f0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianStabilizerNormalizedHaarFactor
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


