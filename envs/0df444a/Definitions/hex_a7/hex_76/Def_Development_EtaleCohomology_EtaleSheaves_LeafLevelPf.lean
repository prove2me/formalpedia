-- Prove2me | Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:25:37.58794+00:00
-- url     : https://prove2.me/theorems/a776084a-2509-53f5-bcf1-068cbbfdcdcf
-- title:
--   Leaf Level Pf
-- statement:
--   Definitions and structural lemmas for Leaf Level Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLevelPf.lean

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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafLevelPf
abbrev cone0 (R : Type) [CommRing R] {P Q : PSh} (g : P ⟶ Q) : Cx R :=
  mappingCone ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map g))
def LeafDisc : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {P Q : PSh} (g : P ⟶ Q) (n : ℤ),
  Subsingleton (HK R (mappingCone ((chains R).map (disc.map g))) F n) → Subsingleton (HK R (cone0 R g) F n)
def LeafFilt : Prop := GlobalTheory.EtC.A1 → ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {E E' : Spc} (f : E ⟶ E'),
  (∀ p : ℕ, ∀ n : ℤ, n < c - p → Subsingleton (HK R (cone0 R (f.app (op (SimplexCategory.mk p)))) F n)) →
  ∀ n : ℤ, n < c → Subsingleton (HK R (mappingCone ((chains R).map f)) F n)
end LateralTheory.E.LeafLevelPf


