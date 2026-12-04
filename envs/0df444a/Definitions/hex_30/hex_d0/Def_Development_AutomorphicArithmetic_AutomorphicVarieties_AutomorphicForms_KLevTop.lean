-- Prove2me | Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:39:24.880925+00:00
-- url     : https://prove2.me/theorems/30d04aff-7fe0-5fc9-adc2-2f7f561bcbd9
-- title:
--   KLev Top
-- statement:
--   Definitions and structural lemmas for KLev Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
namespace UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}
end UpperTheory.V.Af


