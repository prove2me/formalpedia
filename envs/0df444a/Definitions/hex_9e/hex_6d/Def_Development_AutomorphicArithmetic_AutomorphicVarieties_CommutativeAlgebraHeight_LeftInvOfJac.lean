-- Prove2me | Definitions.hex_9e.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_LeftInvOfJac
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_LeftInvOfJac
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:26:49.643484+00:00
-- url     : https://prove2.me/theorems/9e6d8e26-6d96-4e5a-b22c-77f51ddeb7af
-- title:
--   Left Inv Of Jac
-- statement:
--   Definitions and structural lemmas for Left Inv Of Jac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/LeftInvOfJac.lean

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_c0.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DUnit
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_9e.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_BcChiTmul
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DKillsPoly
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.MvPolynomial.Nilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA


