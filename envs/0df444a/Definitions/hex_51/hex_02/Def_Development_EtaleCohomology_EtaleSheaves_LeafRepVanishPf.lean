-- Prove2me | Definitions.hex_51.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepVanishPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafRepVanishPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:00.77916+00:00
-- url     : https://prove2.me/theorems/51029cad-4761-5e03-9e5d-14df7781ed6b
-- title:
--   Leaf Rep Vanish Pf
-- statement:
--   Definitions and structural lemmas for Leaf Rep Vanish Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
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
namespace LateralTheory.E.LeafRepVanishPf
variable (R : Type) [CommRing R]
end LateralTheory.E.LeafRepVanishPf


