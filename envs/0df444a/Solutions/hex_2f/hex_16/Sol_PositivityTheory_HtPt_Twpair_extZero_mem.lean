-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.extZero_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:54:18.793654+00:00
-- url     : https://prove2.me/submissions/3699f0b0-1bd7-4b59-a4f9-035b4f8f5ebe

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Theorems.hex_c6.hex_54.Thm_PositivityTheory_HtPt_Twpair_translate_mem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution {H : Subgroup T} {A : Subalgebra R (H → R)} (hA : IsHopfOrder A) (t : T) {a : H → R}
    (ha : a ∈ A) : extZero H t a ∈ indOrder H.subtype A := by
  intro u
  by_cases hu : t⁻¹ * u ∈ H
  · have := translate_mem hA ha ⟨_, hu⟩
    convert this using 1
    funext h
    have h1 : t⁻¹ * (u * H.subtype h) ∈ H := by
      rw [← mul_assoc]; exact H.mul_mem hu h.2
    simp only [extZero]
    rw [dif_pos h1]
    congr 1
    exact Subtype.ext (mul_assoc _ _ _).symm
  · have : (fun h : H => extZero H t a (u * H.subtype h)) = 0 := by
      funext h
      have h1 : ¬ t⁻¹ * (u * H.subtype h) ∈ H := by
        rw [← mul_assoc]
        exact fun h1 => hu ((H.mul_mem_cancel_right h.2).1 h1)
      simp only [extZero]
      rw [dif_neg h1]
      rfl
    rw [this]
    exact A.zero_mem
end PositivityTheory.HtPt.Twpair
