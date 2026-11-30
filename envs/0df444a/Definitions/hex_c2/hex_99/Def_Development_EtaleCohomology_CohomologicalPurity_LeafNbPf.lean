-- Prove2me | Definitions.hex_c2.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafNbPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:31:02.429497+00:00
-- url     : https://prove2.me/theorems/c29942bd-c71b-559c-9c67-fae530465195
-- title:
--   Leaf Nb Pf
-- statement:
--   Definitions and structural lemmas for Leaf Nb Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.CohomologicalPurity.NbPf
variable {A B : Type} [CommRing A] [CommRing B]
def psi (φ : A →+* B) (I : Ideal A) (hb : Function.Bijective (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map)) :
    B →+* A ⧸ I :=
  (RingEquiv.ofBijective _ hb).symm.toRingHom.comp (Ideal.Quotient.mk (I.map φ))
end LateralTheory.CohomologicalPurity.NbPf


