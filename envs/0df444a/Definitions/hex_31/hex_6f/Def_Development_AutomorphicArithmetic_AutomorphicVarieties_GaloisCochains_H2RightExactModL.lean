-- Prove2me | Definitions.hex_31.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2RightExactModL
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2RightExactModL
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:25:27.346984+00:00
-- url     : https://prove2.me/theorems/316f6b69-5ed0-52b6-b482-c91badce2117
-- title:
--   H2 Right Exact Mod L
-- statement:
--   Definitions and structural lemmas for H2 Right Exact Mod L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/H2RightExactModL.lean

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
section
variable {k G M : Type} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
end


