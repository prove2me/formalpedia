-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_sum_initial_f80bb6f467b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:40:45.755067+00:00
-- url     : https://prove2.me/submissions/50ede1b1-b3b0-4369-86a5-2e3d347bc378

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution (g : Finset K → V) (s : Finset K) :
    ∑ m ∈ s, (g (s.filter (· ≤ m)) - g (s.filter (· < m))) = g s - g ∅ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert has]
    have e1 : (insert a s).filter (· ≤ a) = insert a s := by
      apply Finset.filter_true_of_mem
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (ha x hx).le
    have e2 : (insert a s).filter (· < a) = s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ha x hx⟩
    have e3 : ∀ m ∈ s, (insert a s).filter (· ≤ m) = s.filter (· ≤ m) := fun m hm => by
      rw [Finset.filter_insert, if_neg (not_le.mpr (ha m hm))]
    have e4 : ∀ m ∈ s, (insert a s).filter (· < m) = s.filter (· < m) := fun m hm => by
      rw [Finset.filter_insert, if_neg (not_lt.mpr (ha m hm).le)]
    rw [e1, e2, Finset.sum_congr rfl (fun m hm => by rw [e3 m hm, e4 m hm]), ih]
    abel
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
