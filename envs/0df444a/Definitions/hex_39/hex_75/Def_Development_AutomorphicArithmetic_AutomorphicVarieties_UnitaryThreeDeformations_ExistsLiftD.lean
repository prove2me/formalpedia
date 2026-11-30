-- Prove2me | Definitions.hex_39.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsLiftD
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsLiftD
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:26:01.614503+00:00
-- url     : https://prove2.me/theorems/39754afa-966f-570f-9cfe-9b60e07f777a
-- title:
--   Exists Lift D
-- statement:
--   Definitions and structural lemmas for Exists Lift D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsLiftD.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Definitions.hex_d4.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonMap
import Definitions.hex_8a.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonGr
import Definitions.hex_6f.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonEx
import Definitions.hex_57.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriCanon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
section
open UpperTheory.V.UnitaryThreeInertia.TorStep
variable {O A D : Type} [CommRing O] [CommRing A] [IsLocalRing A] [Algebra O A] [Group D]
end


