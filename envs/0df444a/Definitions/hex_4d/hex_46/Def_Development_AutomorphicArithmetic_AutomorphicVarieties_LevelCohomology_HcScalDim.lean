-- Prove2me | Definitions.hex_4d.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcScalDim
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcScalDim
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:15:08.456647+00:00
-- url     : https://prove2.me/theorems/4d46d864-fd78-52b2-a501-0ae7aa86f8b2
-- title:
--   Hc Scal Dim
-- statement:
--   Definitions and structural lemmas for Hc Scal Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcScalDim.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.X


