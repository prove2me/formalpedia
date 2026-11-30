-- Prove2me | Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
-- name    : ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:09.020265+00:00
-- url     : https://prove2.me/theorems/498337f4-71b5-46ac-8a2e-a5c5bbab906e
-- title:
--   Lat Unr Char A
-- statement:
--   Definitions and structural lemmas for Lat Unr Char A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.T1
open NumberField IsDedekindDomain Polynomial
variable {E : Type} [Field E] [NumberField E]
def lat_cp (θ : 𝓞 E) : Polynomial ℤ := LinearMap.charpoly (Algebra.lmul ℤ (𝓞 E) θ)
end ReciprocityTheory.ChartRestriction.T1
end


