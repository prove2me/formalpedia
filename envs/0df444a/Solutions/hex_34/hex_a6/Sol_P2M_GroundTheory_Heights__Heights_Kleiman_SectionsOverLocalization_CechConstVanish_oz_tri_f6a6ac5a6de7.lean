-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_tri_f6a6ac5a6de7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:37.021027+00:00
-- url     : https://prove2.me/submissions/f5867892-5c4e-4f69-b1db-5c66524bdd18

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
import Theorems.hex_be.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_tri_0d116a771544
import Theorems.hex_e8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_tri_sub_5597deb68598
import Theorems.hex_ee.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_of_lt_d71e2301e72a
import Theorems.hex_22.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_self_3f0c9d754217
import Theorems.hex_a5.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_oz_swap_167d3169c2c0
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
variable (z : Cell K ι 1 → V)
variable {G : ∀ k, Finset (ι k)} (hz : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 z I = 0)
include hz
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution {a : ∀ k, ι k} (ha : ∀ l, a l ∈ G l) {k : K} {x u v : ι k} (hx : x ∈ G k) (hu : u ∈ G k)
    (hv : v ∈ G k) : oz z a k x v - oz z a k x u = oz z a k u v := by
  have hA : ∀ p q r : ι k, p ∈ G k → q ∈ G k → r ∈ G k → p < q → q < r →
      oz z a k p r = oz z a k p q + oz z a k q r := by
    intro p q r hp hq hr hpq hqr
    have e := hz _ (tri_sub ha hpq hqr hp hq hr)
    rw [constD_tri] at e
    rw [oz_of_lt z hpq, oz_of_lt z hqr, oz_of_lt z (hpq.trans hqr), ← sub_eq_zero, ← neg_eq_zero, ← e]
    abel
  by_cases e1 : x = u
  · subst e1; rw [oz_self, sub_zero]
  by_cases e2 : u = v
  · subst e2; rw [oz_self, sub_self]
  by_cases e3 : x = v
  · subst e3; rw [oz_self, zero_sub, oz_swap z a k u x, neg_neg]
  rw [sub_eq_iff_eq_add']
  have s1 := oz_swap z a k x u
  have s2 := oz_swap z a k u v
  have s3 := oz_swap z a k x v
  rcases lt_or_gt_of_ne e1 with h1 | h1 <;> rcases lt_or_gt_of_ne e2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne e3 with h3 | h3
  all_goals first
    | exact absurd (h1.trans h2) (lt_asymm h3)
    | exact absurd (h2.trans h1) (lt_asymm h3)
    | exact hA x u v hx hu hv h1 h2
    | (first
        | have hh := hA u x v hu hx hv h1 h3
        | have hh := hA u v x hu hv hx h2 h3
        | have hh := hA x v u hx hv hu h3 h2
        | have hh := hA v x u hv hx hu h3 h1
        | have hh := hA v u x hv hu hx h2 h1
       simp only [s1, s2, s3] at hh ⊢
       first
        | (rw [← sub_eq_zero] at hh ⊢; rw [← hh]; abel1)
        | (rw [← sub_eq_zero] at hh ⊢; rw [← neg_eq_zero, ← hh]; abel1))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
