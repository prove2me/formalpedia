-- Prove2me | Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
-- name    : Development_EtaleCohomology_KummerTheory_AdicLimPfKer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T23:44:28.873769+00:00
-- url     : https://prove2.me/theorems/0b7f32e8-07cd-54ab-a083-7a971765e181
-- title:
--   Adic Lim Pf Ker
-- statement:
--   Definitions and structural lemmas for Adic Lim Pf Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfKer.lean

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_82.hex_1e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
universe u
namespace LateralTheory.KummerTheory.KerPf
variable (l : ℕ) [Fact l.Prime]
end LateralTheory.KummerTheory.KerPf
namespace LateralTheory.KummerTheory
end LateralTheory.KummerTheory


