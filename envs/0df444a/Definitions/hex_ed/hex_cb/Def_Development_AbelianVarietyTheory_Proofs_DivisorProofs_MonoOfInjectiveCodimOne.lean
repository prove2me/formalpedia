-- Prove2me | Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfInjectiveCodimOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfInjectiveCodimOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:48.9714+00:00
-- url     : https://prove2.me/theorems/edcb69ce-20f3-560a-9746-0a4ae88119b3
-- title:
--   Mono Of Injective Codim One
-- statement:
--   Definitions and structural lemmas for Mono Of Injective Codim One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoOfInjectiveCodimOne.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_1d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoOfNoEmbOfInjectiveGenSpecial
import Definitions.hex_04.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelGenericSpecialDvrStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Definitions.hex_76.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfMinorDivisibilityStatement
import Definitions.hex_04.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesOfEpimorphismStatement
import Definitions.hex_e0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ImageDescent
end GlobalTheory.ImageDescent


