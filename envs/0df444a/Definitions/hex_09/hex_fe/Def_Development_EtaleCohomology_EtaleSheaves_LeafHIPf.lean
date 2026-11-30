-- Prove2me | Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafHIPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:16.325703+00:00
-- url     : https://prove2.me/theorems/09fe2bed-a1eb-4714-92e3-7936eec69b2b
-- title:
--   Leaf HIPf
-- statement:
--   Definitions and structural lemmas for Leaf HIPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafHIPf.lean

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafHIPf
def polyEquiv (A : Type) [CommRing A] : MvPolynomial (Fin 1) A ≃ₐ[A] Polynomial A :=
  MvPolynomial.uniqueAlgEquiv A (Fin 1)
end LateralTheory.E.LeafHIPf


