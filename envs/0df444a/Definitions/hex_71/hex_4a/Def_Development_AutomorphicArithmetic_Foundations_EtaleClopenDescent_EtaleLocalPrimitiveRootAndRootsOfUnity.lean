-- Prove2me | Definitions.hex_71.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleLocalPrimitiveRootAndRootsOfUnity
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleLocalPrimitiveRootAndRootsOfUnity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:48.471062+00:00
-- url     : https://prove2.me/theorems/714a69a3-165f-51bf-97df-8fc56dad7428
-- title:
--   Etale Local Primitive Root And Roots Of Unity
-- statement:
--   Definitions and structural lemmas for Etale Local Primitive Root And Roots Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleLocalPrimitiveRootAndRootsOfUnity.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace UpperTheory.Cb.PrimLoc
open Polynomial
end UpperTheory.Cb.PrimLoc


