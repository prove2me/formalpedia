-- Prove2me | Definitions.hex_60.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadFin
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadFin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:14:32.172832+00:00
-- url     : https://prove2.me/theorems/602cde15-9839-4eff-9f82-1bf231759706
-- title:
--   Rad Fin
-- statement:
--   Definitions and structural lemmas for Rad Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/RadFin.lean

import Mathlib
import Definitions.hex_13.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_FactorApply
import Definitions.hex_80.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RadFinAdjoinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open UpperTheory.Lit.HoweDuality


