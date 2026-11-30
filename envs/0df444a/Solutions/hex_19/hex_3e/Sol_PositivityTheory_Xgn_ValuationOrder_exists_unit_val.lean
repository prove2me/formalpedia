-- Prove2me | solution 1 for PositivityTheory.Xgn.ValuationOrder.exists_unit_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:57:44.869028+00:00
-- url     : https://prove2.me/submissions/b4610410-65fc-4005-8e26-86faf254753c

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
import Theorems.hex_d5.hex_a1.Thm_PositivityTheory_Xgn_ValuationOrder_valAt_unique
import Theorems.hex_32.hex_41.Thm_PositivityTheory_Xgn_ValuationOrder_valAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
namespace PositivityTheory.Xgn.ValuationOrder
theorem _root_.solution (hξ : IsCptGen ξ) {h : genPt ξ ⤳ centre z} {b : Ω} (hb : unitAt ξ ⟨centre z, h⟩ b) :
    ∃ u : Rˣ, ValAt ξ z b u := by
  obtain ⟨h0, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hb
  have h1 : ValAt ξ z b _ := ⟨h, s, hs, rfl⟩
  have h2 : ValAt ξ z b⁻¹ _ := ⟨h, t, ht, rfl⟩
  have h3 := valAt_mul h1 h2
  rw [mul_inv_cancel₀ h0] at h3
  have h4 : ValAt ξ z 1 1 := ⟨h, 1, map_one _, map_one _⟩
  exact ⟨Units.mkOfMulEqOne _ _ (valAt_unique hξ h3 h4), h1⟩
end PositivityTheory.Xgn.ValuationOrder
