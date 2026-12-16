-- Prove2me | Definitions.hex_04.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairSeesawIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairSeesawIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:52:27.301767+00:00
-- url     : https://prove2.me/theorems/0433e46a-7d10-57c9-bd07-80931daed595
-- title:
--   Adapted Plane Pair Seesaw Identity
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Seesaw Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairSeesawIdentity.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestrictionStatement
import Definitions.hex_3e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneThetaIntegralStatement
import Definitions.hex_c4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneLocalFactorStatement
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
namespace GlobalTheory.MixXLevi
end GlobalTheory.MixXLevi


