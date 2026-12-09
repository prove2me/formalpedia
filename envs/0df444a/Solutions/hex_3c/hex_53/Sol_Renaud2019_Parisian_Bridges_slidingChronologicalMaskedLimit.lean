-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingChronologicalMaskedLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:35.138039+00:00
-- url     : https://prove2.me/submissions/75070aa1-2fc2-47c7-b5e0-1f50885ebbda

import Theorems.hex_0d.hex_88.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalGradientLimit
import Theorems.hex_63.hex_d2.Thm_Renaud2019_Parisian_Bridges_slidingNestedMaskLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false
noncomputable section

open scoped Classical in
theorem solution (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d B : ℝ → ℝ) (hd : Continuous d)
    (x t v u T r : ℝ) (hT : 0 < T) (hv : v ∈ Ioo (0:ℝ) 1)
    (S : ℝ → Prop) (hS : ∀ a b : ℝ, a ≤ b → S b → S a)
    (hB : ContinuousAt B t)
    (hX : t ∈ Ioc (0:ℝ) T → ContinuousWithinAt X (Ici t) t)
    (hDl : t ∈ Ioc (0:ℝ) T → Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : t ∈ Ioc (0:ℝ) T → Tendsto D (𝓝[>] t) (𝓝 r)) :
    Tendsto (fun n =>
      let s := t-v*h n
      if s ∈ Ioo (0:ℝ) T ∧ S s then B s*d (x + X (t+(1-v)*h n) -
        ((1-u)*D s+u*D (t+(1-v)*h n))) else 0)
      atTop (𝓝 (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, S s) then
        B t*d (x+X t-((1-u)*D t+u*r)) else 0)) := by
  classical
  let l (n : ℕ) := t-v*h n
  let a (n : ℕ) := t+(1-v)*h n
  have hl₀ : Tendsto l atTop (𝓝 t) := by
    simpa [l] using (tendsto_const_nhds.sub (hlim.const_mul v) :
      Tendsto (fun n => t-v*h n) atTop (𝓝 (t-v*0)))
  have hl₁ : ∀ n, l n < t := fun n => sub_lt_self t (mul_pos hv.1 (hh n))
  have hmask := Renaud2019.Parisian.Bridges.slidingNestedMaskLimit h hh hlim S hS t v hv.1
  by_cases ht : t ∈ Ioc (0:ℝ) T
  · have hlm : ∀ᶠ n in atTop, l n ∈ Ioo (0:ℝ) T := by
      filter_upwards [hl₀.eventually (Ioi_mem_nhds ht.1)] with n hn
      exact ⟨hn,(hl₁ n).trans_le ht.2⟩
    by_cases hSL : ∀ s<t, S s
    · have hlimD := Renaud2019.Parisian.Bridges.slidingChronologicalGradientLimit
        h hh hlim X D d hd x t v u hv r (hX ht) (hDl ht) (hDr ht)
      have H := (hB.tendsto.comp hl₀).mul hlimD
      rw [if_pos (show t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, S s) from ⟨ht,hSL⟩)]
      apply H.congr'
      filter_upwards [hlm,hmask] with n hn hnS
      change B (l n)*d (x+X (a n)-((1-u)*D (l n)+u*D (a n))) =
        (if l n ∈ Ioo (0:ℝ) T ∧ S (l n) then _ else 0)
      rw [if_pos ⟨hn,hnS.mpr hSL⟩]
    · rw [if_neg (fun H => hSL H.2)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hmask] with n hn
      change 0 = (if l n ∈ Ioo (0:ℝ) T ∧ S (l n) then _ else 0)
      rw [if_neg (fun H => hSL (hn.mp H.2))]
  · have hnl : ∀ᶠ n in atTop, l n ∉ Ioo (0:ℝ) T := by
      have hh' : t ≤ 0 ∨ T < t := by
        by_cases H : t ≤ 0
        · exact Or.inl H
        · exact Or.inr (lt_of_not_ge (fun h => ht ⟨lt_of_not_ge H,h⟩))
      rcases hh' with h|h
      · exact Eventually.of_forall (fun n hn => (hl₁ n).not_ge (h.trans hn.1.le))
      · filter_upwards [hl₀.eventually (Ioi_mem_nhds h)] with n hn h
        exact hn.not_ge h.2.le
    rw [if_neg (fun H => ht H.1)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hnl] with n hn
    change 0 = (if l n ∈ Ioo (0:ℝ) T ∧ S (l n) then _ else 0)
    rw [if_neg (fun H => hn H.1)]
