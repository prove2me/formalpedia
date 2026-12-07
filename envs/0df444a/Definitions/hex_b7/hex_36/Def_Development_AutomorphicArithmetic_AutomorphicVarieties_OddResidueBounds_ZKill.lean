-- Prove2me | Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZKill
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZKill
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:08.934155+00:00
-- url     : https://prove2.me/theorems/b736715e-cc68-5c1d-98b1-3bd14311da9a
-- title:
--   ZKill
-- statement:
--   Definitions and structural lemmas for ZKill, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZKill.lean

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_86.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ResKill
import Definitions.hex_48.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_TotKill
import Definitions.hex_e8.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_NearLevel
import Definitions.hex_c4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ContinuousToTorsionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd


