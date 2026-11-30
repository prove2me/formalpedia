-- Prove2me | Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:49.399799+00:00
-- url     : https://prove2.me/theorems/824870d3-12f9-54c4-9476-e12b93f1adbb
-- title:
--   Image Mem Of Gens
-- statement:
--   Definitions and structural lemmas for Image Mem Of Gens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ImageMemOfGens.lean

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Small
open Formalism.BasicNotions NumberField IsDedekindDomain Ideal UpperTheory.InertGen
open scoped Pointwise
variable {R : Ranks} (H : Host R)
end UpperTheory.Small


