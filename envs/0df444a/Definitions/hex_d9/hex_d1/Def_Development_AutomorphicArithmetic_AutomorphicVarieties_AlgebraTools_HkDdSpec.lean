-- Prove2me | Definitions.hex_d9.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDdSpec
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDdSpec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:18:55.840201+00:00
-- url     : https://prove2.me/theorems/d9d10985-6f0a-4135-824a-4a3b892c0402
-- title:
--   Hk Dd Spec
-- statement:
--   Definitions and structural lemmas for Hk Dd Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDdSpec.lean

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_1b.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdPrimesDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk
def sb {n : ℕ} (i j : Fin n) : Fin n → Fin n := fun k => if k = j then i else k


