-- Prove2me | Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
-- name    : Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:45.524413+00:00
-- url     : https://prove2.me/theorems/7e5b79a3-a480-5d8b-bbbc-8a96c515d129
-- title:
--   First Chern Naturality
-- statement:
--   Definitions and structural lemmas for First Chern Naturality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FirstChernNaturality.lean

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.FirstChernNaturality
variable {R : Type} [CommRing R]
end LateralTheory.E.FirstChernNaturality


