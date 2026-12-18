-- Prove2me | solution 1 for ScreeningFrontiers.se_frontier_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:32.013156+00:00
-- url     : https://prove2.me/submissions/dac39bd9-934c-4ef4-b6aa-b127d43a50dc

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers Filter Topology


theorem sefacts_le_ext {tl th : ℝ} (h : tl < th) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc tl th))
    (hg : ContinuousOn g (Icc tl th)) (hle : ∀ t ∈ Ioo tl th, f t ≤ g t) :
    ∀ t ∈ Icc tl th, f t ≤ g t := by
  intro t ht
  have hcl : t ∈ closure (Ioo tl th) := by rw [closure_Ioo h.ne]; exact ht
  have hne : (𝓝[Ioo tl th] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact le_of_tendsto_of_tendsto ((hf t ht).mono Ioo_subset_Icc_self)
    ((hg t ht).mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall hle)

theorem sefacts_deriv_nonneg {tl th : ℝ} {f : ℝ → ℝ} {d t : ℝ} (ht : t ∈ Ioo tl th)
    (hd : HasDerivWithinAt f d (Icc tl th) t) (hm : MonotoneOn f (Icc tl th)) : 0 ≤ d := by
  have hD : HasDerivAt f d t := hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  apply ge_of_tendsto hD.tendsto_slope_zero_right
  have hI : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 (th - t) := Ioo_mem_nhdsGT (by linarith [ht.2])
  filter_upwards [hI] with h hh
  have : f t ≤ f (t + h) := hm ⟨ht.1.le, ht.2.le⟩ ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    (by linarith [hh.1])
  simp only [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hh.1.le) (by linarith)

theorem sefacts_strict {tl th : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc tl th, HasDerivWithinAt f (f' t) (Icc tl th) t)
    (hpos : ∀ t ∈ Ioo tl th, 0 < f' t) : StrictMonoOn f (Icc tl th) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc tl th)
  · exact fun t ht => (hd t ht).continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact hpos t ht

theorem solution {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X)
    (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt) (Xs : Set X)
    (hXs : IsSEFrontier v vt o tl th Xs) :
    IsCompact (insert o Xs) ∧ IsTotalOn (surplusLE v tl th) (insert o Xs) ∧
      ∀ x ∈ insert o Xs, ∀ y ∈ insert o Xs, surplusLE v tl th x y → x ≠ y →
        StrictMonoOn (fun t => v y t - v x t) (Icc tl th) := by
  obtain ⟨htlth, -, hvo, -, -, hder, hmono⟩ := hM
  obtain ⟨hpos, hcpt, -, S, ξ, hXsS, hanti⟩ := hXs
  have hcont : ∀ x, ContinuousOn (v x) (Icc tl th) := fun x t ht => (hder x t ht).continuousWithinAt
  have hIoo : (Ioo tl th).Nonempty := nonempty_Ioo.mpr htlth
  have hLTLE : ∀ x y, surplusLT v tl th x y → surplusLE v tl th x y := fun x y h =>
    sefacts_le_ext htlth (hcont x) (hcont y) (fun t ht => (h t ht).le)
  have hLTnot : ∀ x y, surplusLT v tl th x y → ¬ surplusLE v tl th y x := by
    intro x y h h'
    obtain ⟨t, ht⟩ := hIoo
    exact absurd (h' t (Ioo_subset_Icc_self ht)) (not_le.mpr (h t ht))
  have hoLE : ∀ y, surplusLE v tl th o y := by
    intro y t ht
    rw [hvo]
    by_cases hy : y = o
    · rw [hy, hvo]
    · exact (hpos y hy t ht).le
  have hnotLEo : ∀ y, y ≠ o → ¬ surplusLE v tl th y o := by
    intro y hy h
    have := h tl ⟨le_rfl, htlth.le⟩
    rw [hvo] at this
    linarith [hpos y hy tl ⟨le_rfl, htlth.le⟩]
  have hXtri : ∀ x ∈ Xs, ∀ y ∈ Xs, x = y ∨
      (surplusLT v tl th x y ∧ elasLT v vt o tl th y x) ∨
      (surplusLT v tl th y x ∧ elasLT v vt o tl th x y) := by
    intro x hx y hy
    rw [hXsS] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    rcases lt_trichotomy s s' with h | h | h
    · exact Or.inr (Or.inl (hanti s hs s' hs' h))
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inr (hanti s' hs' s hs h))
  refine ⟨hcpt.insert o, ⟨fun x _ t _ => le_rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy hyx
    by_cases hxo : x = o
    · by_cases hyo : y = o
      · rw [hxo, hyo]
      · exact absurd (hxo ▸ hyx) (hnotLEo y hyo)
    · by_cases hyo : y = o
      · exact absurd (hyo ▸ hxy) (hnotLEo x hxo)
      · rcases hXtri x (hx.resolve_left hxo) y (hy.resolve_left hyo) with h | h | h
        · exact h
        · exact absurd hyx (hLTnot x y h.1)
        · exact absurd hxy (hLTnot y x h.1)
  · intro x _ y _ z _ hxy hyz t ht
    exact (hxy t ht).trans (hyz t ht)
  · intro x hx y hy
    by_cases hxo : x = o
    · left; rw [hxo]; exact hoLE y
    by_cases hyo : y = o
    · right; rw [hyo]; exact hoLE x
    rcases hXtri x (hx.resolve_left hxo) y (hy.resolve_left hyo) with h | h | h
    · left; rw [h]; intro t _; exact le_rfl
    · left; exact hLTLE x y h.1
    · right; exact hLTLE y x h.1
  · intro x hx y hy hxy hne
    by_cases hyo : y = o
    · exfalso
      have hxo : x ≠ o := fun h => hne (h.trans hyo.symm)
      exact hnotLEo x hxo (hyo ▸ hxy)
    by_cases hxo : x = o
    · rw [hxo]
      simp only [hvo, sub_zero]
      exact hmono y hyo
    rcases hXtri x (hx.resolve_left hxo) y (hy.resolve_left hyo) with h | h | h
    · exact absurd h hne
    · obtain ⟨hlt, hel⟩ := h
      have hel' : ∀ t ∈ Ioo tl th, vt x t / v x t < vt y t / v y t := by
        rcases hel with ⟨h1, _⟩ | ⟨_, _, h3⟩
        · exact absurd h1 hxo
        · exact h3
      apply sefacts_strict (f' := fun t => vt y t - vt x t)
        (fun t ht => (hder y t ht).sub (hder x t ht))
      intro t ht
      have htI : t ∈ Icc tl th := Ioo_subset_Icc_self ht
      have hvx := hpos x hxo t htI
      have hvy := hpos y hyo t htI
      have hvtx : 0 ≤ vt x t := sefacts_deriv_nonneg ht (hder x t htI) (hmono x hxo).monotoneOn
      have hL : 0 ≤ vt x t / v x t := div_nonneg hvtx hvx.le
      have h1 : vt x t / v x t * v y t < vt y t := by
        have := mul_lt_mul_of_pos_right (hel' t ht) hvy
        rwa [div_mul_cancel₀ _ hvy.ne'] at this
      have h2 : vt x t / v x t * v x t = vt x t := div_mul_cancel₀ _ hvx.ne'
      have h3 : 0 ≤ vt x t / v x t * (v y t - v x t) := mul_nonneg hL (by linarith [hlt t ht])
      nlinarith
    · exact absurd hxy (hLTnot y x h.1)
