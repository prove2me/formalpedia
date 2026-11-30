-- Prove2me | Definitions.hex_44.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresIndep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PresIndep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:22:04.634747+00:00
-- url     : https://prove2.me/theorems/447df0e3-219d-4f2f-b1a6-9eaf8104331a
-- title:
--   Pres Indep
-- statement:
--   Definitions and structural lemmas for Pres Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/PresIndep.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartClosed
import Definitions.hex_dd.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_MapPart
import Definitions.hex_b2.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PiSpanVariable
import Definitions.hex_ed.hex_a5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DensePiDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
section
variable {O : Type} [CommRing O] [IsLocalRing O] {X : Type} [AddCommGroup X] {R : Type} [CommRing R]
  [Algebra O R] [IsCO O R] (W : WPres O X R)
end


