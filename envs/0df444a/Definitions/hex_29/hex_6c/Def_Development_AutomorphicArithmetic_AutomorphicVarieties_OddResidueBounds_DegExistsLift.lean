-- Prove2me | Definitions.hex_29.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DegExistsLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DegExistsLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:03:59.263565+00:00
-- url     : https://prove2.me/theorems/296c6061-38f0-5cd4-8021-83de21a436ee
-- title:
--   Deg Exists Lift
-- statement:
--   Definitions and structural lemmas for Deg Exists Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/DegExistsLift.lean

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_20.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_compsup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd


