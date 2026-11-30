-- Prove2me | Definitions.hex_9e.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartAffPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafChartAffPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:27:56.414537+00:00
-- url     : https://prove2.me/theorems/9e7d2306-4221-5baa-88b0-659d4242ad8d
-- title:
--   Leaf Chart Aff Pf
-- statement:
--   Definitions and structural lemmas for Leaf Chart Aff Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartAffPf.lean

import Definitions.hex_5e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartPf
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
namespace LateralTheory.E.LeafChartAffPf
def ChartGeo : Prop := ∀ {X Z S : Scheme.{0}} (p : X ⟶ S) (ι : Z ⟶ X) [IsClosedImmersion ι] (d e : ℕ)
  [SmoothOfRelativeDimension (e + d) p] [SmoothOfRelativeDimension e (ι ≫ p)] (x : X), x ∈ Set.range ι →
  ∀ W : X.Opens, x ∈ W → ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B) (I : Ideal B),
    Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B ∧
    (∀ P : Ideal B, P.IsPrime → I ≤ P → ∃ g ∉ P,
      Algebra.IsStandardSmoothOfRelativeDimension e A (Localization.Away g ⧸ I.map (algebraMap B (Localization.Away g)))) ∧
    ∃ (j : Spec (CommRingCat.of B) ⟶ X) (_ : IsOpenImmersion j), x ∈ Set.range j ∧ Set.range j ⊆ (W : Set X) ∧
      ∀ y : Spec (CommRingCat.of B), j y ∈ Set.range ι ↔ I ≤ (show PrimeSpectrum B from y).asIdeal
def StdAway : Prop := ∀ (n : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (g : B),
  Algebra.IsStandardSmoothOfRelativeDimension n A B →
    Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away g)
def ChartAway : Prop := LateralTheory.E.LeafChartPf.LeafChartAway
end LateralTheory.E.LeafChartAffPf


