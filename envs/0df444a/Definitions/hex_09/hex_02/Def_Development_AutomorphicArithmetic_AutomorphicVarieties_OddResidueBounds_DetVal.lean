-- Prove2me | Definitions.hex_09.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DetVal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_DetVal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:11:47.155615+00:00
-- url     : https://prove2.me/theorems/0902fda9-9a16-5e84-8a7d-b57067054cad
-- title:
--   Det Val
-- statement:
--   Definitions and structural lemmas for Det Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/DetVal.lean

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_c3.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Detint
import Definitions.hex_02.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Sumval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd


