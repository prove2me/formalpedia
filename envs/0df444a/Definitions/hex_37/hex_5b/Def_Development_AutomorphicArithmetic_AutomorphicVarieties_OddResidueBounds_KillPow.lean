-- Prove2me | Definitions.hex_37.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_KillPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_KillPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:23.492582+00:00
-- url     : https://prove2.me/theorems/375b013b-cc54-5959-91a4-094c24443585
-- title:
--   Kill Pow
-- statement:
--   Definitions and structural lemmas for Kill Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/KillPow.lean

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_24.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActEx
import Definitions.hex_40.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActFacts
import Definitions.hex_13.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ActConj
import Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZKill
import Definitions.hex_5a.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AdjKill
import Definitions.hex_09.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DetVal
import Definitions.hex_86.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_BdxLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd


