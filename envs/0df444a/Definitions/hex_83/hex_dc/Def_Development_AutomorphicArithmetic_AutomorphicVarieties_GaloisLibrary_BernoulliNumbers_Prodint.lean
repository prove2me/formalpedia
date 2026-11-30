-- Prove2me | Definitions.hex_83.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Prodint
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Prodint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:37:25.905971+00:00
-- url     : https://prove2.me/theorems/83dc0c0c-98cb-4291-bf48-74d3337ba088
-- title:
--   Prodint
-- statement:
--   Definitions and structural lemmas for Prodint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/BernoulliNumbers/Prodint.lean

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_da.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Ratprod
import Definitions.hex_55.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primmap
import Definitions.hex_9d.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primmem
import Definitions.hex_75.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Denupper
import Definitions.hex_b0.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BNzC
import Definitions.hex_68.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Parity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern


