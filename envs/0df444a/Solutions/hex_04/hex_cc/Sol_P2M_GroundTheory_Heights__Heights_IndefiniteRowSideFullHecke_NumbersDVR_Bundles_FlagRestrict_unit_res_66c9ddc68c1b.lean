-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_unit_res_66c9ddc68c1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:49:15.564801+00:00
-- url     : https://prove2.me/submissions/e7c67dcd-c098-40f4-b473-366be7ee1b1a

import Mathlib
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Definitions.hex_b8.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictBundle
import Theorems.hex_d2.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartRing_sub_f0fc288cd78b
import Theorems.hex_a1.hex_22.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_inv_mem_of_rs_ne_zero_5a3a4857fc33
import Theorems.hex_d0.hex_97.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mem_locAlg_of_pow_mul_f4d41e92e85f
import Theorems.hex_2c.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_one_4b03c195606b
import Theorems.hex_74.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_pow_5319fab34727


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {f w : Ω}
    (hf : f ∈ chartRing O (mseg x) s) (hf0 : rs x Q f ≠ 0) (hw : IsUnitOn O (mseg x) s f w) :
    w ∈ locAlg x Q ∧ w⁻¹ ∈ locAlg x Q ∧ rs x Q w ≠ 0 ∧
      IsUnitOn (kap O) (mseg (genPt (kap O) Q)) s (rs x Q f) (rs x Q w) := by
  obtain ⟨hw0, ⟨n, hn⟩, ⟨n', hn'⟩⟩ := hw
  have h1 := mem_locAlg_of_pow_mul hPQ hs hf hf0 hn
  have h2 := mem_locAlg_of_pow_mul hPQ hs hf hf0 hn'
  have h3 : rs x Q w * rs x Q w⁻¹ = 1 := by rw [← rs_mul hPQ h1 h2, mul_inv_cancel₀ hw0, rs_one hPQ]
  have h4 : rs x Q w ≠ 0 := left_ne_zero_of_mul_eq_one h3
  have hfl := (chartRing_sub hPQ hs hf).1
  refine ⟨h1, h2, h4, h4, ⟨n, ?_⟩, ⟨n', ?_⟩⟩
  · rw [← rs_pow hPQ hfl, ← rs_mul hPQ (pow_mem hfl n) h1]
    exact (chartRing_sub hPQ hs hn).2
  · rw [← (inv_mem_of_rs_ne_zero hPQ h1 h4).2, ← rs_pow hPQ hfl, ← rs_mul hPQ (pow_mem hfl n') h2]
    exact (chartRing_sub hPQ hs hn').2
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
