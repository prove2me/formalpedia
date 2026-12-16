-- Prove2me | Definitions.hex_d9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolumeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolumeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:39.480346+00:00
-- url     : https://prove2.me/theorems/d9ca5552-f44d-5ec6-bcd9-33deaaad7a78
-- title:
--   Herm Adapted Compact Open Volume Statement
-- statement:
--   Definitions and structural lemmas for Herm Adapted Compact Open Volume Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermAdaptedCompactOpenVolumeStatement.lean

import Mathlib
import Definitions.hex_fd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolume
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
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
open GlobalTheory.Doubling (absE)


