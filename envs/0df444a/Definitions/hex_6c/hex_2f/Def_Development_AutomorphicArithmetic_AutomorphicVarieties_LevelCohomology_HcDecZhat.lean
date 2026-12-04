-- Prove2me | Definitions.hex_6c.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDecZhat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDecZhat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:47:23.199761+00:00
-- url     : https://prove2.me/theorems/6c2f52cd-18fa-5b6c-bb26-866baa796552
-- title:
--   Hc Dec Zhat
-- statement:
--   Definitions and structural lemmas for Hc Dec Zhat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcDecZhat.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_40.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_IneFixRoots
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Definitions.hex_1a.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DzExistsPrime
import Definitions.hex_6b.hex_c6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DerivativeLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.X
section SlopeTestRemainingChoices
open Formalism.GaloisCohomology UpperTheory.V.Base
end SlopeTestRemainingChoices


