-- Prove2me | Definitions.hex_e5.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanWPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafVanWPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:48.722137+00:00
-- url     : https://prove2.me/theorems/e5459194-b761-5011-8dd4-38b66a042767
-- title:
--   Leaf Van WPf
-- statement:
--   Definitions and structural lemmas for Leaf Van WPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanWPf.lean

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
namespace LateralTheory.E.LeafVanWPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafVan0Pf
section Cone
variable {C : Type*} [Category C] [Preadditive C] {K L M : CochainComplex C ℤ} (φ : K ⟶ L) [HomologicalComplex.HasHomotopyCofiber φ]
end Cone
section Geo
variable {R : Type} [CommRing R] (F : Shv R)
end Geo
end LateralTheory.E.LeafVanWPf


