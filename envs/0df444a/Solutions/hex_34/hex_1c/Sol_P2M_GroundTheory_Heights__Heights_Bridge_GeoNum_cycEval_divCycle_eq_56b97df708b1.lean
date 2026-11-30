-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_cycEval_divCycle_eq_56b97df708b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:49:28.44843+00:00
-- url     : https://prove2.me/submissions/ba49c8bd-e196-4ca2-b9e9-e7335a2157fb

import Mathlib
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_2d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PIntNumPoint
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Theorems.hex_8b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_comap_sup_span_45ba483d0587
import Theorems.hex_f1.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_isRelevant_comap_iff_ac54f202c1a1
import Theorems.hex_c5.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Bridge_GeoNum_multAt_comap_fc3e2b0146c7
import Theorems.hex_f6.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Bridge_multAt_eq_toNat_f8855e745589
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Bridge
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.Bridge.GeoNum
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (p : ℕ) [Fact p.Prime]
namespace GroundTheory.Heights₂.Heights.Bridge.GeoNum
theorem _root_.solution (Q : Ideal (MRing ι (ZMod p))) (s : MRing ι ℤ)
    (N : Ideal (MRing ι (ZMod p)) → ℤ) (g : Ideal (MRing ι ℤ) → ℤ)
    (h : ∀ W', divCycle Q (red p s) W' ≠ 0 → N W' = g (W'.comap (red p))) :
    cycEval N (divCycle Q (red p s)) =
      ∑ᶠ W ∈ Geo.divSupp (Q.comap (red p)) s,
        (Geo.multAt (Q.comap (red p) ⊔ Ideal.span {s}) W : ℤ) * g W := by
  classical
  have hJ : Q.comap (red p) ⊔ Ideal.span {s} = (Q ⊔ Ideal.span {red p s}).comap (red p) := by
    rw [comap_sup_span p Q {s}, Set.image_singleton]
  have hS : Geo.divSupp (Q.comap (red p)) s = Ideal.comap (red p) ''
      {W' | W' ∈ (Q ⊔ Ideal.span {red p s}).minimalPrimes ∧ IsRelevant W'} := by
    ext W
    simp only [Geo.divSupp, Set.mem_ofPred_eq, hJ,
      Ideal.comap_minimalPrimes_eq_of_surjective (red_surjective p), Set.mem_image]
    constructor
    · rintro ⟨⟨W', hW', rfl⟩, hr⟩
      exact ⟨W', ⟨hW', (isRelevant_comap_iff p W').mp hr⟩, rfl⟩
    · rintro ⟨W', ⟨hW', hr⟩, rfl⟩
      exact ⟨⟨W', hW', rfl⟩, (isRelevant_comap_iff p W').mpr hr⟩
  have hsupp : ∀ (f : Ideal (MRing ι (ZMod p)) → ℤ) (T : Set (Ideal (MRing ι (ZMod p)))),
      Function.support f ⊆ T → ∑ᶠ W ∈ T, f W = ∑ᶠ W, f W := by
    intro f T hT
    rw [← finsum_mem_inter_support f T, Set.inter_eq_right.mpr hT, ← finsum_mem_univ f,
      ← finsum_mem_inter_support f Set.univ, Set.univ_inter]
  rw [hS, finsum_mem_image (Ideal.comap_injective_of_surjective _ (red_surjective p)).injOn, hJ]
  unfold cycEval
  rw [← hsupp _ {W' | W' ∈ (Q ⊔ Ideal.span {red p s}).minimalPrimes ∧ IsRelevant W'}]
  · refine finsum_mem_congr rfl fun W' hW' => ?_
    have : W'.IsPrime := hW'.1.1.1
    have hd : divCycle Q (red p s) W' =
        ((NumbersDVR.multAt (Q ⊔ Ideal.span {red p s}) W').toNat : ℤ) := by
      unfold divCycle
      exact dif_pos hW'
    rw [multAt_eq_toNat, multAt_comap, ← hd]
    by_cases h0 : divCycle Q (red p s) W' = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h W' h0]
  · intro W' hW'
    by_contra hT
    apply hW'
    show divCycle Q (red p s) W' * N W' = 0
    unfold divCycle
    rw [dif_neg (show ¬ (_ ∧ _) from hT), zero_mul]
end GroundTheory.Heights₂.Heights.Bridge.GeoNum
