-- Prove2me | Definitions.hex_6b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:32.550639+00:00
-- url     : https://prove2.me/theorems/6b0d2605-3230-55c9-afd4-4141b8ecef32
-- title:
--   Skew Adapted Pair Integral Statement
-- statement:
--   Definitions and structural lemmas for Skew Adapted Pair Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairIntegralStatement.lean

import Mathlib
import Definitions.hex_b9.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairIntegral
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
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


