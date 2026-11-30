-- Prove2me | Definitions.hex_cc.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_Residue
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_Residue
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:24:35.902574+00:00
-- url     : https://prove2.me/theorems/cc1fd321-eb5b-595b-94dd-e5c119422923
-- title:
--   Residue
-- statement:
--   Definitions and structural lemmas for Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/Residue.lean

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K]
end KStar.IdealValuations


