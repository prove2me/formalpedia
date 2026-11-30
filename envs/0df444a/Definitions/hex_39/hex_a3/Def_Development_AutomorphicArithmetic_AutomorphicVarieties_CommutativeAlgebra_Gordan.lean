-- Prove2me | Definitions.hex_39.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Gordan
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Gordan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:11.29317+00:00
-- url     : https://prove2.me/theorems/39a349ea-9e37-5dae-94d3-08b05d8196fd
-- title:
--   Gordan
-- statement:
--   Definitions and structural lemmas for Gordan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/Gordan.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.WellFounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg


