-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_chart_iff_e45c5732aaf1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:36.572137+00:00
-- url     : https://prove2.me/submissions/afc146a7-a141-4b4b-9eb4-844104828752

import Mathlib
import Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Theorems.hex_da.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_xpow_0314ba28fc63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
theorem _root_.solution [DecidableEq K] {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (t : K → ℤ) (s : Ω) (G : MRing ι) (δ : K → ℕ) :
    aeval y G = s * (∏ k, y ⟨k, c k⟩ ^ (-t k)) * ∏ k, y ⟨k, c k⟩ ^ δ k ↔
      aeval y (G * ArakelovGeometry.xpow c fun k ↦ (t k).toNat) =
        s * aeval y (ArakelovGeometry.xpow c (δ + fun k ↦ (-t k).toNat)) := by
  have hu : (∏ k, y ⟨k, c k⟩ ^ (t k).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hc k)
  have hzu : (∏ k, y ⟨k, c k⟩ ^ (-t k)) * ∏ k, y ⟨k, c k⟩ ^ (t k).toNat =
      ∏ k, y ⟨k, c k⟩ ^ (-t k).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hc k)]
    congr 1
    linarith [Int.toNat_sub_toNat_neg (t k)]
  have hsplit : ∏ k, y ⟨k, c k⟩ ^ (δ + fun k ↦ (-t k).toNat) k =
      (∏ k, y ⟨k, c k⟩ ^ δ k) * ∏ k, y ⟨k, c k⟩ ^ (-t k).toNat := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [Pi.add_apply, pow_add]
  rw [map_mul, aeval_xpow, aeval_xpow, hsplit, ← hzu]
  exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ mul_right_cancel₀ hu (by rw [h]; ring)⟩
end GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
