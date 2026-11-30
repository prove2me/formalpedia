-- Prove2me | Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:28:11.655059+00:00
-- url     : https://prove2.me/theorems/f17b8c5f-d929-5fca-8eec-08400cd8d4fe
-- title:
--   Leaf Poly Pf
-- statement:
--   Definitions and structural lemmas for Leaf Poly Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPolyPf.lean

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
namespace LateralTheory.CohomologicalPurity.LeafPolyPf
def kap (d e : ℕ) (R : Type) [CommRing R] :
    MvPolynomial (Fin d ⊕ Fin e) R →+* MvPolynomial (Fin d) (MvPolynomial (Fin e) R) :=
  eval₂Hom (C.comp C) (Sum.elim 0 fun i => C (X i))
end LateralTheory.CohomologicalPurity.LeafPolyPf


