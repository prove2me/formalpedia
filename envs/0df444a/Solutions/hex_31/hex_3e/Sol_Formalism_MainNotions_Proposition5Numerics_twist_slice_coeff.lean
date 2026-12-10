-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.twist_slice_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:18:22.927852+00:00
-- url     : https://prove2.me/submissions/4f533f08-b3a7-4c3d-81d1-17675b32d3ac

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
import Theorems.hex_52.hex_9e.Thm_Formalism_MainNotions_Proposition5Numerics_offT_support
import Theorems.hex_97.hex_58.Thm_Formalism_MainNotions_Proposition5Numerics_offT_add
import Theorems.hex_19.hex_df.Thm_Formalism_MainNotions_Proposition5Numerics_offT_eq_self
import Theorems.hex_c1.hex_ad.Thm_Formalism_MainNotions_Proposition5Numerics_slice_sum
import Theorems.hex_07.hex_85.Thm_Formalism_MainNotions_Proposition5Numerics_twist_slice_off
import Theorems.hex_2f.hex_33.Thm_Formalism_MainNotions_Proposition5Numerics_twistSub_monomial_off


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
variable (LL : Letters ι) (S : Set ι) (j : Fin n)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hST : S ⊆ T) (M : ι × Fin n →₀ ℕ) (hM : M ∈ F.support.image (offT T))
    (m : ι × Fin n →₀ ℕ) (hm : m ∈ (twistSub LL S j (sliceT T F M)).support) :
    (twistSub LL S j F).coeff (m + M) = (twistSub LL S j (sliceT T F M)).coeff m := by
  have hoff : ∀ M' ∈ F.support.image (offT T), ∀ v ∈ M'.support, v.1 ∉ T := by
    intro M' hM'
    obtain ⟨mo, _, rfl⟩ := Finset.mem_image.1 hM'
    exact offT_support T mo
  have hsum : twistSub LL S j F =
      ∑ M' ∈ F.support.image (offT T), twistSub LL S j (sliceT T F M') * monomial M' 1 := by
    conv_lhs => rw [slice_sum T F]
    rw [map_sum]
    refine Finset.sum_congr rfl fun M' hM' => ?_
    rw [map_mul, twistSub_monomial_off LL S j M' fun v hv hvS => hoff M' hM' v hv (hST hvS)]
  rw [hsum, coeff_sum, Finset.sum_eq_single M]
  · rw [coeff_mul_monomial', if_pos le_add_self, add_tsub_cancel_right, mul_one]
  · intro M' hM' hne
    rw [coeff_mul_monomial']
    split_ifs with hle
    · by_contra hc
      have hc' : (twistSub LL S j (sliceT T F M')).coeff (m + M - M') ≠ 0 := left_ne_zero_of_mul hc
      have h1 := twist_slice_off T F LL S j M' _ (mem_support_iff.2 hc')
      have h2 := twist_slice_off T F LL S j M m hm
      have h3 : m + M - M' + M' = m + M := tsub_add_cancel_of_le hle
      have h4 := congrArg (offT T) h3
      rw [offT_add, offT_add, h1, h2, zero_add, zero_add, offT_eq_self T M' (hoff M' hM'),
        offT_eq_self T M (hoff M hM)] at h4
      exact hne h4
    · rfl
  · intro h
    exact absurd hM h
end Formalism.MainNotions.Proposition5Numerics
