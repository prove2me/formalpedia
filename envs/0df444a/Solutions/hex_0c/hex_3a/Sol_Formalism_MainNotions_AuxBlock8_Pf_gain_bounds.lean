-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.gain_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:54:05.97317+00:00
-- url     : https://prove2.me/submissions/25c2e47d-34a6-461b-96ab-f58a01f09f03

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_48.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_a_bounds
import Theorems.hex_7c.hex_fb.Thm_Formalism_MainNotions_AuxBlock8_Pf_gam_facts
import Theorems.hex_72.hex_57.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_reps
import Theorems.hex_ff.hex_ff.Thm_Formalism_MainNotions_AuxBlock8_Pf_VV_subset_reps
import Theorems.hex_99.hex_c3.Thm_Formalism_MainNotions_AuxBlock8_Pf_orbit_max_le
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (a b : HH D → ℤ) (hW : InWin L a b)
    (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    0 ≤ gainP X K a b p j ∧ gainP X K a b p j ≤ 4 * (D.host.TT.card : ℝ) * L.sc.a / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 ≤ L.sc.a := le_trans zero_le_one (sc_one_lt_a L.sc).le
  have hT : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
  have hR : 0 ≤ 4 * (D.host.TT.card : ℝ) * L.sc.a / (p : ℝ) := by positivity
  unfold gainP
  split_ifs with hc
  · exact ⟨le_rfl, hR⟩
  · constructor
    · exact add_nonneg (Finset.sum_nonneg (fun t0 _ => le_max_of_le_right (le_max_right _ _)))
        (Finset.sum_nonneg (fun t0 _ => le_max_right _ _))
    · have h1 : ∑ t0 ∈ VV X K a b p, max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) ≤
          ∑ t0 ∈ VV X K a b p, gam p * ∑ s ∈ topsOn X p t0, al L a s :=
        Finset.sum_le_sum (fun t0 _ => (orbit_max_le P X K hK a b hW p hp j hj t0).2)
      have h2 : ∑ t0 ∈ reps X p \ VV X K a b p, max (g0 X K a b p j t0) 0 ≤
          ∑ t0 ∈ reps X p \ VV X K a b p, gam p * ∑ s ∈ topsOn X p t0, al L a s :=
        Finset.sum_le_sum (fun t0 _ => (orbit_max_le P X K hK a b hW p hp j hj t0).1)
      have h3 := Finset.sum_sdiff (VV_subset_reps X K a b p) (f := fun t0 => gam p * ∑ s ∈ topsOn X p t0, al L a s)
      have h3' : ∑ t0 ∈ reps X p, gam p * ∑ s ∈ topsOn X p t0, al L a s = gam p * ∑ s ∈ D.host.TT, al L a s := by
        rw [← Finset.mul_sum, sum_reps]
      rw [h3'] at h3
      have h4 : ∑ s ∈ D.host.TT, al L a s ≤ (D.host.TT.card : ℝ) * (6 / 5 * L.sc.a) := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ (fun s hs => (a_bounds P a b hW s hs).2.2.2.2)
      obtain ⟨hg0, hg1⟩ := gam_facts p hp
      have h5 := mul_le_mul_of_nonneg_left h4 hg0
      have h6 : gam p * ((D.host.TT.card : ℝ) * (6 / 5 * L.sc.a)) ≤
          4 / 3 * (1 / p) * ((D.host.TT.card : ℝ) * (6 / 5 * L.sc.a)) :=
        mul_le_mul_of_nonneg_right hg1 (by positivity)
      have h7 : 4 / 3 * (1 / (p : ℝ)) * ((D.host.TT.card : ℝ) * (6 / 5 * L.sc.a)) =
          2 / 5 * (4 * (D.host.TT.card : ℝ) * L.sc.a / (p : ℝ)) := by
        field_simp
        ring
      linarith
end Formalism.MainNotions.AuxBlock8.Pf
