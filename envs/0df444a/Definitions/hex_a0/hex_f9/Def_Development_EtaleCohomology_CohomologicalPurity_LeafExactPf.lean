-- Prove2me | Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:41.824971+00:00
-- url     : https://prove2.me/theorems/a0f90543-d701-5439-a6c4-96262517e13c
-- title:
--   Leaf Exact Pf
-- statement:
--   Definitions and structural lemmas for Leaf Exact Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
abbrev zpb (f : A ⟶ B) {n : ℤ} (b : Cocycle B I n) : Cocycle A I n := zcomp (Cocycle.ofHom f) b (zero_add n)
end ExactPf
end LateralTheory.CohomologicalPurity.Bd


