-- Prove2me | Definitions.hex_17.hex_80.Def_ReciprocityTheory_Chebotarev_CycTail
-- name    : ReciprocityTheory_Chebotarev_CycTail
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T03:55:42.324782+00:00
-- url     : https://prove2.me/theorems/1780f05d-f7e7-44e5-930a-1a3f2d3d51fa
-- title:
--   Cyc Tail
-- statement:
--   Definitions and structural lemmas for Cyc Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/CycTail.lean

import Definitions.hex_ad.hex_26.Def_ReciprocityTheory_Chebotarev_NZIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]
noncomputable def primeBelow (q : Prm E) : ℕ := Ideal.absNorm (q.asIdeal.under ℤ)
end ReciprocityTheory.Cheb


