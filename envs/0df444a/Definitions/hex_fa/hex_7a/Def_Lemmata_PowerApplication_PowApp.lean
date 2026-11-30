-- Prove2me | Definitions.hex_fa.hex_7a.Def_Lemmata_PowerApplication_PowApp
-- name    : Lemmata_PowerApplication_PowApp
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T00:33:47.396731+00:00
-- url     : https://prove2.me/theorems/fa7af20f-0f75-4cd0-85ab-484307f2417a
-- title:
--   Pow App
-- statement:
--   Definitions and structural lemmas for Pow App, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/PowerApplication/PowApp.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
namespace Bl.PowerApplication
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
end Bl.PowerApplication


