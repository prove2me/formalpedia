-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chartRing_le_dehomAt_range_796c06df8052
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:56:53.779582+00:00
-- url     : https://prove2.me/submissions/49dfad9c-dcf0-4f15-bda9-bdd6090ee05d

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_b6.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_dehomAt_of_isHomogeneous_9ebe6ac1a0de
import Theorems.hex_56.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_isField_dehomAt_range_59fabdde0e29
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1)
    {j : Fin (N + 1)} (hj : y j ≠ 0) (I : Chart y) : chartRing S y I ≤ (dehomAt S y j).range := by
  have hF := isField_dehomAt_range hdim hj
  rintro _ ⟨f, s, e, hs, hf, hse, rfl⟩
  have hs0 := eval_ne_zero_of_mem_monos I hs
  have hje : y j ^ e ≠ 0 := pow_ne_zero _ hj
  have hb : (⟨dehomAt S y j s, AlgHom.mem_range_self _ _⟩ : (dehomAt S y j).range) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp only [dehomAt_of_isHomogeneous j hse, ZeroMemClass.coe_zero] at this
    exact div_ne_zero hs0 hje this
  obtain ⟨c, hc⟩ := hF.mul_inv_cancel hb
  have hc' : (c : K) = aeval y (X j ^ e : Poly S N) / aeval y s := by
    have := congrArg Subtype.val hc
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, dehomAt_of_isHomogeneous j hse] at this
    simp only [map_pow, aeval_X]
    field_simp at this ⊢
    linear_combination this
  have : aeval y f / aeval y s = dehomAt S y j f * c := by
    rw [hc', dehomAt_of_isHomogeneous j hf]
    simp only [map_pow, aeval_X]
    field_simp
  rw [this]
  exact mul_mem (AlgHom.mem_range_self _ _) c.2
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
