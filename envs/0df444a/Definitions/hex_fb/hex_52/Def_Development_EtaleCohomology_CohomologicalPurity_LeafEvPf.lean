-- Prove2me | Definitions.hex_fb.hex_52.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEvPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafEvPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:48.946361+00:00
-- url     : https://prove2.me/theorems/fb524139-797b-4e64-94c2-99257c1e8535
-- title:
--   Leaf Ev Pf
-- statement:
--   Definitions and structural lemmas for Leaf Ev Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEvPf.lean

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
namespace LateralTheory.CohomologicalPurity.DictPf
section
variable {R : Type} [CommRing R] {G : Shv R} {X : Scheme.{0}}
end
end LateralTheory.CohomologicalPurity.DictPf


