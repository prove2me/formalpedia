-- Prove2me | Definitions.hex_5e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafChartPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:41.900217+00:00
-- url     : https://prove2.me/theorems/5ef15a45-ff96-407c-bd25-ebc853c7f8a3
-- title:
--   Leaf Chart Pf
-- statement:
--   Definitions and structural lemmas for Leaf Chart Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartPf.lean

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
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.E.LeafChartPf
def LeafChartAff : Prop := ∀ {X Z S : Scheme.{0}} (p : X ⟶ S) (ι : Z ⟶ X) [IsClosedImmersion ι] (d e : ℕ)
  [SmoothOfRelativeDimension (e + d) p] [SmoothOfRelativeDimension e (ι ≫ p)] (x : X), x ∈ Set.range ι →
  ∀ W : X.Opens, x ∈ W → ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B) (I : Ideal B),
    Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B ∧
    Algebra.IsStandardSmoothOfRelativeDimension e A (B ⧸ I) ∧
    ∃ (j : Spec (CommRingCat.of B) ⟶ X) (_ : IsOpenImmersion j), x ∈ Set.range j ∧ Set.range j ⊆ (W : Set X) ∧
      ∀ y : Spec (CommRingCat.of B), j y ∈ Set.range ι ↔ I ≤ (show PrimeSpectrum B from y).asIdeal
def LeafChartAway : Prop := ∀ {X : Scheme.{0}} (Y : Set X) (B : Type) [CommRing B] (j : Spec (CommRingCat.of B) ⟶ X)
  [IsOpenImmersion j] (I : Ideal B) (g : B),
  (∀ y : Spec (CommRingCat.of B), j y ∈ Y ↔ I ≤ (show PrimeSpectrum B from y).asIdeal) →
  ∃ (j' : Spec (CommRingCat.of (Localization.Away g)) ⟶ X) (_ : IsOpenImmersion j'), Set.range j' ⊆ Set.range j ∧
    (∀ y : Spec (CommRingCat.of B), g ∉ (show PrimeSpectrum B from y).asIdeal → j y ∈ Set.range j') ∧
    ∀ y' : Spec (CommRingCat.of (Localization.Away g)), j' y' ∈ Y ↔
      I.map (algebraMap B (Localization.Away g)) ≤ (show PrimeSpectrum (Localization.Away g) from y').asIdeal
end LateralTheory.E.LeafChartPf


