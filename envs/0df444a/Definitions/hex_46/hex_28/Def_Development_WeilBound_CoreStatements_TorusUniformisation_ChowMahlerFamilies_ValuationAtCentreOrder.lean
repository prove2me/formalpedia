-- Prove2me | Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:07:57.21358+00:00
-- url     : https://prove2.me/theorems/46286fc9-acc2-4a96-ad6e-929488896fb3
-- title:
--   Valuation At Centre Order
-- statement:
--   Definitions and structural lemmas for Valuation At Centre Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace PositivityTheory.Xgn.ValuationOrder
theorem specializes_comp {X : Scheme.{0}} {R S : CommRingCat.{0}} [IsLocalRing R] [IsLocalRing S]
    (z : Spec R ⟶ X) (φ : R ⟶ S) :
    (Spec.map φ ≫ z) (IsLocalRing.closedPoint S) ⤳ z (IsLocalRing.closedPoint R) := by
  have h := (IsLocalRing.specializes_closedPoint
    ((Spec.map φ) (IsLocalRing.closedPoint S))).map z.continuous
  exact (Scheme.Hom.comp_apply (Spec.map φ) z (IsLocalRing.closedPoint S)).symm ▸ h
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
section
variable {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
end
end PositivityTheory.Xgn.ValuationOrder


