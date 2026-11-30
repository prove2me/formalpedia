-- Prove2me | Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:43:39.077231+00:00
-- url     : https://prove2.me/theorems/b02318aa-ebda-595a-a876-e2cd2f2c8352
-- title:
--   Nu Host
-- statement:
--   Definitions and structural lemmas for Nu Host, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/CyclotomicOrders/NuHost.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_NuRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
namespace UpperTheory.KStar
def nuBudget (D : D7) : ℝ := Real.log (D.host.QS : ℝ) + Real.log ((D.R.t * D.R.r : ℕ) : ℝ)
end UpperTheory.KStar


