-- Prove2me | Definitions.hex_bd.hex_61.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_AutApprox
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_AutApprox
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:19:35.494572+00:00
-- url     : https://prove2.me/theorems/bd61d1ec-a728-40ac-9ed5-4fe4e93043e8
-- title:
--   Aut Approx
-- statement:
--   Definitions and structural lemmas for Aut Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RootsOfUnity/AutApprox.lean

import Mathlib
import Definitions.hex_fc.hex_1c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuBasic
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_TotientLeOfCycPowEqOne
import Definitions.hex_7a.hex_b9.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuSumApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField KStar.Tree


