-- Prove2me | Definitions.hex_81.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrNoeth
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrNoeth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:11:47.865392+00:00
-- url     : https://prove2.me/theorems/8117d26b-f668-5ef9-8712-4733bcbf8399
-- title:
--   Gr Noeth
-- statement:
--   Definitions and structural lemmas for Gr Noeth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GrNoeth.lean

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_bc.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_WPresGrZeroIsCOOfMemMaximalIdeal
import Definitions.hex_b6.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GrGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg


