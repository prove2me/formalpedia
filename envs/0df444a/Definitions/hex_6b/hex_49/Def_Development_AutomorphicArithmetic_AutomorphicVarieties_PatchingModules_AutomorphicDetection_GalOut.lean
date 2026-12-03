-- Prove2me | Definitions.hex_6b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_GalOut
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_GalOut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:05:33.312473+00:00
-- url     : https://prove2.me/theorems/6b496c68-224d-528a-9c4d-80a8af11784b
-- title:
--   Gal Out
-- statement:
--   Definitions and structural lemmas for Gal Out, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AutomorphicDetection/GalOut.lean

import Definitions.hex_5b.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_S6
import Definitions.hex_73.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlCSmul
import Definitions.hex_82.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_SelmerRankBoundLaurent
import Definitions.hex_f6.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EvenCocyclesLiftLaurent
import Definitions.hex_1f.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_SelmerSpannedByKappaLaurentAlt
import Definitions.hex_b1.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_PresOut0
import Definitions.hex_a3.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_CotangentIndependentOfResidues
import Definitions.hex_0a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DiscImp
import Definitions.hex_e5.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_RfEx
import Definitions.hex_5e.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_OoExKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Pa
end UpperTheory.V.Pa


