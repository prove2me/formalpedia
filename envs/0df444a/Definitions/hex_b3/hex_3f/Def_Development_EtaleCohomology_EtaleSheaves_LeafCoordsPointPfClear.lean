-- Prove2me | Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:49:57.507526+00:00
-- url     : https://prove2.me/theorems/b33fdcea-89eb-52c7-b8ac-774e14709ac0
-- title:
--   Leaf Coords Point Pf Clear
-- statement:
--   Definitions and structural lemmas for Leaf Coords Point Pf Clear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointPfClear.lean

import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LateralTheory.E.LeafCoordsPointPf
open LateralTheory.E.LeafCoordsPf
open scoped Pointwise
def LeafCoordsPointLoc : Prop := ∀ (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
  Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B → Algebra.IsStandardSmoothOfRelativeDimension e A (B ⧸ I) →
  ∀ P : Ideal B, P.IsPrime → I ≤ P → ∃ (t : Fin d → B) (y : Fin e → B),
    (∀ j, t j ∈ I) ∧ (∀ x ∈ I, ∃ s ∉ P, s • x ∈ Ideal.span (Set.range t) ⊔ P • I) ∧
    (∀ ω : Ω[B⁄A], ∃ s ∉ P, s • ω ∈ Submodule.span B (Set.range (dyt (A := A) y t)) ⊔ P • ⊤)
end LateralTheory.E.LeafCoordsPointPf


