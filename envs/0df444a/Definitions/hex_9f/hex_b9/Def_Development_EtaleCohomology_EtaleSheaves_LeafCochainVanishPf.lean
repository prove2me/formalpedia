-- Prove2me | Definitions.hex_9f.hex_b9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCochainVanishPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafCochainVanishPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:44.635135+00:00
-- url     : https://prove2.me/theorems/9fb966bb-36af-53b7-b571-a21c37017ca4
-- title:
--   Leaf Cochain Vanish Pf
-- statement:
--   Definitions and structural lemmas for Leaf Cochain Vanish Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCochainVanishPf.lean

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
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
namespace LateralTheory.E.LeafCochainVanishPf
variable {R : Type} [CommRing R]
end LateralTheory.E.LeafCochainVanishPf


