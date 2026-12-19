-- Prove2me | Definitions.hex_67.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroIsotropicIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroIsotropicIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T17:15:18.031054+00:00
-- url     : https://prove2.me/theorems/67179214-9105-578c-aab2-f7ced69dee2b
-- title:
--   Exists Nonzero Isotropic Integral Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Isotropic Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroIsotropicIntegralStatement.lean

import Mathlib
import Definitions.hex_2a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroIsotropicIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


