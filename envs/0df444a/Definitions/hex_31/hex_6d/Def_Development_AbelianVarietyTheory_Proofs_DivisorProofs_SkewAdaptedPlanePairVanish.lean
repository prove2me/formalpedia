-- Prove2me | Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairVanish
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairVanish
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:05:33.510195+00:00
-- url     : https://prove2.me/theorems/316d9f1b-b1bb-5a6f-ae05-a716ad1c87b6
-- title:
--   Skew Adapted Plane Pair Vanish
-- statement:
--   Definitions and structural lemmas for Skew Adapted Plane Pair Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairVanish.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairEigenStatement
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
namespace GlobalTheory.MixedUniqueness
end GlobalTheory.MixedUniqueness


