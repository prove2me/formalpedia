-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_proof_7925e120209d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:33:06.828399+00:00
-- url     : https://prove2.me/submissions/3a001b22-b4ad-4309-93a5-72736251f2e7

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsJoinDivCycle
import Definitions.hex_58.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPolynomialLocalizedLength
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_7b.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PJoinDivCycle
import Theorems.hex_d7.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_comap_map_rename_0a31300effaa
import Theorems.hex_8d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_mem_minimalPrimes_map_rename_iff_bfaffdc21e1f
import Theorems.hex_99.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_isRelevant_map_rename_iff_b15921005f33
import Theorems.hex_c9.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_multAt_map_rename_f63f26a48a19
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx liftVar)
noncomputable section
open JoinDivCycle
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace JoinDivCycle
theorem _root_.solution : JoinDivCycle.Statement := by
  intro R _ _ K _ ι _ P f
  classical
  have hinj : Function.Injective (Ideal.map (rename (R := R) (liftVar (ι := ι) ptIdx))) := fun I I' h => by
    rw [← comap_map_rename I, ← comap_map_rename I']
    exact congrArg (Ideal.comap (rename (R := R) (liftVar (ι := ι) ptIdx))) h
  have hsup : P.map (rename (R := R) (liftVar (ι := ι) ptIdx)) ⊔
      Ideal.span {rename (R := R) (liftVar (ι := ι) ptIdx) f} =
      (P ⊔ Ideal.span {f}).map (rename (R := R) (liftVar (ι := ι) ptIdx)) := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hsupp : ∀ Q, Q.map (rename (R := R) (liftVar (ι := ι) ptIdx)) ∈
      ReciprocityTheory.ChartRestriction.G.Geo.divSupp (P.map (rename (R := R) (liftVar (ι := ι) ptIdx)))
        (rename (R := R) (liftVar (ι := ι) ptIdx) f) ↔ Q ∈ ReciprocityTheory.ChartRestriction.G.Geo.divSupp P f := by
    intro Q
    show (_ ∈ _ ∧ _) ↔ (_ ∈ _ ∧ _)
    rw [hsup, mem_minimalPrimes_map_rename_iff]
    constructor
    · rintro ⟨⟨Q₀, hQ₀, h⟩, hr⟩
      obtain rfl := hinj h
      exact ⟨hQ₀, (isRelevant_map_rename_iff Q₀ hQ₀.1.1.ne_top).1 hr⟩
    · rintro ⟨hQ, hr⟩
      exact ⟨⟨Q, hQ, rfl⟩, (isRelevant_map_rename_iff Q hQ.1.1.ne_top).2 hr⟩
  ext W
  by_cases hW : ∃ Q : Ideal (MRing ι R), Q.map (rename (R := R) (liftVar (ι := ι) ptIdx)) = W
  · obtain ⟨Q, rfl⟩ := hW
    rw [Finsupp.mapDomain_apply hinj]
    simp only [ReciprocityTheory.ChartRestriction.G.Geo.divCycle, Finsupp.ofSupportFinite_coe]
    by_cases hQ : Q ∈ ReciprocityTheory.ChartRestriction.G.Geo.divSupp P f
    · haveI : Q.IsPrime := hQ.1.1.1
      rw [if_pos ((hsupp Q).2 hQ), if_pos hQ,
        multAt_map_rename P Q (le_sup_left.trans hQ.1.1.2) f]
    · rw [if_neg (fun h => hQ ((hsupp Q).1 h)), if_neg hQ]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨Q, hQ⟩; exact hW ⟨Q, hQ⟩)]
    simp only [ReciprocityTheory.ChartRestriction.G.Geo.divCycle, Finsupp.ofSupportFinite_coe]
    rw [if_neg]
    rintro ⟨hmin, -⟩
    rw [hsup, mem_minimalPrimes_map_rename_iff] at hmin
    obtain ⟨Q, -, hQ⟩ := hmin
    exact hW ⟨Q, hQ⟩
end JoinDivCycle
end GroundTheory.Heights₂.Heights.NumbersDVR
