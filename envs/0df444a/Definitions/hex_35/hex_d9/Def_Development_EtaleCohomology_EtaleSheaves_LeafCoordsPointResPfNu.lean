-- Prove2me | Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:02:41.669005+00:00
-- url     : https://prove2.me/theorems/35d97e29-4ff1-5f05-b732-c146b345d8d8
-- title:
--   Leaf Coords Point Res Pf Nu
-- statement:
--   Definitions and structural lemmas for Leaf Coords Point Res Pf Nu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfNu.lean

import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]
def nu : P.ResidueField ⊗[B] Ω[B⁄A] →ₗ[P.ResidueField] P.ResidueField ⊗[B] Ω[(B ⧸ I)⁄A] :=
  LinearMap.baseChange P.ResidueField ((KaehlerDifferential.map A A B (B ⧸ I)).restrictScalars B)
def LeafResDimQ : Prop := ∀ (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
  Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B → Algebra.IsStandardSmoothOfRelativeDimension e A (B ⧸ I) →
  ∀ (P : Ideal B) [P.IsPrime], I ≤ P →
    e ≤ Module.finrank P.ResidueField (P.ResidueField ⊗[B] Ω[(B ⧸ I)⁄A])
end LateralTheory.E.LeafCoordsPointResPf


