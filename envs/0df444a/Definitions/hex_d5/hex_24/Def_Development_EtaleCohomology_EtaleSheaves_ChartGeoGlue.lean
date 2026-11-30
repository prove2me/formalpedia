-- Prove2me | Definitions.hex_d5.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoGlue
-- name    : Development_EtaleCohomology_EtaleSheaves_ChartGeoGlue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:19.589778+00:00
-- url     : https://prove2.me/theorems/d5247201-5ae7-5739-9047-650531cad886
-- title:
--   Chart Geo Glue
-- statement:
--   Definitions and structural lemmas for Chart Geo Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoGlue.lean

import Definitions.hex_9e.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartAffPf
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
namespace LateralTheory.E.ChartGeoPf
def ChartStdGeo : Prop := ∀ {X S : Scheme.{0}} (p : X ⟶ S) (n : ℕ) [SmoothOfRelativeDimension n p] (x : X)
  (W : X.Opens), x ∈ W → ∃ (U : S.Opens) (_ : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
    (hUV : V ≤ p ⁻¹ᵁ U), x ∈ V ∧ V ≤ W ∧ (p.appLE U V hUV).hom.IsStandardSmoothOfRelativeDimension n
def RangeKer : Prop := ∀ {X Z : Scheme.{0}} (ι : Z ⟶ X) [IsClosedImmersion ι] (V : X.Opens) (hV : IsAffineOpen V)
  (y : Spec Γ(X, V)), hV.fromSpec y ∈ Set.range ι ↔ RingHom.ker (ι.app V).hom ≤ (show PrimeSpectrum Γ(X, V) from y).asIdeal
def QuotLoc : Prop := ∀ (n : ℕ) (A B T : Type) [CommRing A] [CommRing B] [CommRing T] [Algebra A B] (π : B →+* T),
  Function.Surjective π → RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (π.comp (algebraMap A B)) →
  ∀ P : Ideal B, P.IsPrime → RingHom.ker π ≤ P → ∃ g ∉ P,
    Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away g ⧸ (RingHom.ker π).map (algebraMap B (Localization.Away g)))
end LateralTheory.E.ChartGeoPf


