-- Prove2me | Definitions.hex_55.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcSpDim
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcSpDim
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:13:02.424986+00:00
-- url     : https://prove2.me/theorems/553dc540-9e31-50e9-8707-faed9262647b
-- title:
--   Hc Sp Dim
-- statement:
--   Definitions and structural lemmas for Hc Sp Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcSpDim.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Module UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.X
section
variable (O : Type) [CommRing O] (k : Type) [Field k] [Algebra O k]
end


