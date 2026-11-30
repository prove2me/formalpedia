-- Prove2me | Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:28:33.3783+00:00
-- url     : https://prove2.me/theorems/a0bf6477-8ca6-54b5-9684-97fcfcfb6f9f
-- title:
--   Leaf Coords Pf
-- statement:
--   Definitions and structural lemmas for Leaf Coords Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise
def dyt {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {d e : ℕ} (y : Fin e → B) (t : Fin d → B) :
    Fin e ⊕ Fin d → Ω[B⁄A] :=
  Sum.elim (fun k => KaehlerDifferential.D A B (y k)) (fun j => KaehlerDifferential.D A B (t j))
def LeafNakH : Prop := ∀ (B M : Type) [CommRing B] [AddCommGroup M] [Module B M] (P : Ideal B), P.IsPrime →
  ∀ (N N' : Submodule B M), N'.FG → ∀ h ∉ P, h • N' ≤ N ⊔ P • N' → ∃ u ∉ P, u • N' ≤ N
def LeafCoordsPoint : Prop := ∀ (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
  Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B → Algebra.IsStandardSmoothOfRelativeDimension e A (B ⧸ I) →
  ∀ P : Ideal B, P.IsPrime → I ≤ P → ∃ h ∉ P, ∃ (t : Fin d → B) (y : Fin e → B),
    (∀ j, t j ∈ I) ∧ h • I ≤ Ideal.span (Set.range t) ⊔ P • I ∧
    h • (⊤ : Submodule B Ω[B⁄A]) ≤ Submodule.span B (Set.range (dyt (A := A) y t)) ⊔ P • ⊤
end LateralTheory.E.LeafCoordsPf


