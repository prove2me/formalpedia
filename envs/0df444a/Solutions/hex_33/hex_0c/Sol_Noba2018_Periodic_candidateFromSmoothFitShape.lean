-- Prove2me | solution 1 for Noba2018.Periodic.candidateFromSmoothFitShape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:09:54.285488+00:00
-- url     : https://prove2.me/submissions/170ffee5-b3b6-4a8c-8b16-9b17fc670dd5

import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (h : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hC : ContinuousOn h (Ioi 0))
    (hleft : ∀ x, 0 < x → x < c → deriv h x < 0)
    (hright : ∀ x > c, 0 < deriv h x)
    (hlim : Tendsto h atTop (𝓝 0)) :
    let b := sSup (insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h x})
    0 ≤ b ∧ b ≤ c ∧
    ((∃ x > 0, 0 < h x) →
      0 < b ∧ b < c ∧ h b = 0 ∧ ∀ y > 0, (0 ≤ h y ↔ y ≤ b)) ∧
    ((¬ ∃ x > 0, 0 < h x) → b = 0 ∧ ∀ y > 0, h y ≤ 0) := by
  dsimp only
  let S : Set ℝ := insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h x}
  change 0 ≤ sSup S ∧ sSup S ≤ c ∧ _ ∧ _
  have hanti : StrictAntiOn h (Ioc 0 c) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 c) (hC.mono fun _ hy => hy.1) ?_
    intro x hx
    rw [interior_Ioc] at hx
    exact hleft x hx.1 hx.2
  have hnegative (x : ℝ) (hx : 0 < x) (hcx : c ≤ x) : h x < 0 := by
    have hm : StrictMonoOn h (Ici x) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici x)
        (hC.mono fun _ hy => hx.trans_le hy) ?_
      intro y hy
      rw [interior_Ici] at hy
      exact hright y (hcx.trans_lt hy)
    have hupper : h (x+1) ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop (x+1)] with y hy
      exact hm.monotoneOn (show x+1 ∈ Ici x by simp)
        (show y ∈ Ici x from (le_add_of_nonneg_right zero_le_one).trans hy) hy
    exact (hm self_mem_Ici (by simp) (by linarith)).trans_le hupper
  have hbound : ∀ x ∈ S, x ≤ c := by
    rintro x (rfl | ⟨hx,hx'⟩)
    · exact hc
    · by_contra! hcx
      exact (not_le_of_gt (hnegative x hx hcx.le)) hx'
  refine ⟨le_csSup ⟨c,hbound⟩ (mem_insert _ _),
    csSup_le ⟨0,mem_insert _ _⟩ hbound, ?_, ?_⟩
  · rintro ⟨a,ha,ha'⟩
    have hac : a < c := by
      by_contra! hh
      exact (not_lt_of_ge (hnegative a ha hh).le) ha'
    have hcn := hnegative c (ha.trans hac) le_rfl
    have hI : ContinuousOn h (Icc a c) := hC.mono fun _ hx => ha.trans_le hx.1
    obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc' hac.le hI
      (show (0:ℝ) ∈ Icc (h c) (h a) from ⟨hcn.le,ha'.le⟩)
    have hz0 : 0 < z := ha.trans_le hz.1
    have hzc : z < c := by
      refine lt_of_le_of_ne hz.2 ?_
      rintro rfl
      linarith
    have hsign (y : ℝ) (hy : 0 < y) : (0 ≤ h y ↔ y ≤ z) := by
      constructor
      · intro hh
        by_contra! hzy
        by_cases hyc : y ≤ c
        · have hh' := hanti ⟨hz0,hzc.le⟩ ⟨hy,hyc⟩ hzy
          linarith
        · exact (not_le_of_gt (hnegative y hy (le_of_not_ge hyc))) hh
      · intro hyz
        have hh := hanti.antitoneOn ⟨hy,hyz.trans hzc.le⟩ ⟨hz0,hzc.le⟩ hyz
        linarith
    have hsS : IsGreatest S z := by
      refine ⟨Or.inr ⟨hz0,hzero.ge⟩, ?_⟩
      rintro y (rfl | ⟨hy,hh⟩)
      · exact hz0.le
      · exact (hsign y hy).1 hh
    rw [hsS.csSup_eq]
    exact ⟨hz0,hzc,hzero,hsign⟩
  · intro hn
    have hnonpos (y : ℝ) (hy : 0 < y) : h y ≤ 0 := by
      exact not_lt.mp (fun hh => hn ⟨y,hy,hh⟩)
    have hsS : IsGreatest S 0 := by
      refine ⟨mem_insert _ _, ?_⟩
      rintro y (rfl | ⟨hy,hh⟩)
      · exact le_rfl
      · have hyc : y < c := by
          by_contra! hyc
          exact (not_le_of_gt (hnegative y hy hyc)) hh
        have hp : h y < h (y/2) :=
          hanti ⟨by linarith, by linarith⟩ ⟨hy,hyc.le⟩ (by linarith)
        exact False.elim ((not_lt_of_ge (hnonpos (y/2) (by linarith))) (hh.trans_lt hp))
    exact ⟨hsS.csSup_eq,hnonpos⟩

#print axioms solution
