-- Prove2me | Definitions.hex_67.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalTail
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalTail
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:13:27.447429+00:00
-- url     : https://prove2.me/theorems/6797c683-dcb9-5dea-8f6a-dc73df207977
-- title:
--   Hc Gal Tail
-- statement:
--   Definitions and structural lemmas for Hc Gal Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcGalTail.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_3b.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcPtTail
import Definitions.hex_2f.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.X


