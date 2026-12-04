-- Prove2me | Definitions.hex_36.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalCount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:45:49.484675+00:00
-- url     : https://prove2.me/theorems/360fffd4-a41f-56e2-92ee-bfd8d99bf6ef
-- title:
--   Hc Gal Count
-- statement:
--   Definitions and structural lemmas for Hc Gal Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcGalCount.lean

import Definitions.hex_e1.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_FiniteCompactlySupportedH1
import Definitions.hex_62.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcFrameOb
import Definitions.hex_b8.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGlobEuler
import Definitions.hex_cc.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcLocEuler
import Definitions.hex_67.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalTail
import Definitions.hex_2f.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalIdx
import Definitions.hex_53.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrIndex
import Definitions.hex_46.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrAbs
import Definitions.hex_6c.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDecZhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.X


