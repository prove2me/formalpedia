-- Prove2me | Definitions.hex_2c.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SumOut
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SumOut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:33.919591+00:00
-- url     : https://prove2.me/theorems/2cffab2b-368c-53ad-9856-5b44490b2da1
-- title:
--   Sum Out
-- statement:
--   Definitions and structural lemmas for Sum Out, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/SumOut.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_dd.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_RedPrime
import Definitions.hex_b5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_Cases
import Definitions.hex_4f.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CardLeLevel
import Definitions.hex_cc.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostLevel
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_e2.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SumBack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


