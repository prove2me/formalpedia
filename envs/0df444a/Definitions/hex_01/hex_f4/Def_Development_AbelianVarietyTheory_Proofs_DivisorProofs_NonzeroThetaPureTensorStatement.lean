-- Prove2me | Definitions.hex_01.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:28:56.359393+00:00
-- url     : https://prove2.me/theorems/01f4a4a6-3e7b-5210-aca6-8d84d4bde536
-- title:
--   Nonzero Theta Pure Tensor Statement
-- statement:
--   Definitions and structural lemmas for Nonzero Theta Pure Tensor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroThetaPureTensorStatement.lean

import Mathlib
import Definitions.hex_49.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensor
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


