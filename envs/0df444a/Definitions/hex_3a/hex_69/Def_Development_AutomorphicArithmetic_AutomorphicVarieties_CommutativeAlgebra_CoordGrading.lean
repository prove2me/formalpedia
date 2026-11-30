-- Prove2me | Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoordGrading
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoordGrading
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:47.453393+00:00
-- url     : https://prove2.me/theorems/3a690d78-5d9c-511e-9454-694aa2608d03
-- title:
--   Coord Grading
-- statement:
--   Definitions and structural lemmas for Coord Grading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/CoordGrading.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_c7.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HomogOfStable
import Definitions.hex_6d.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_EigenMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg


