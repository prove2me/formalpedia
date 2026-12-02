-- Prove2me | solution 1 for StrongWeakEq.Discrete.best_response
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:01:54.794474+00:00
-- url     : https://prove2.me/submissions/84ce5996-5f16-44b6-9044-ecac111d5180

import Mathlib
import Definitions.hex_15.hex_8f.Def_StrongWeakEq_Discrete_BestResponse
import Theorems.hex_1d.hex_04.Thm_StrongWeakEq_Discrete_display_5_4
import Theorems.hex_68.hex_9a.Thm_StrongWeakEq_Discrete_continuity_of_h

open Filter Topology

open StrongWeakEq.Discrete in
theorem solution {N : ℕ} {A : Fin N → Set (Fin N → ℝ)} {κ : ℕ → Fin N → (Fin N → ℝ) → ℝ}
    (hS : DStanding A κ) (hne : ∀ i, (A i).Nonempty)
    (hconv : ∀ i, Convex ℝ (A i)) (hclosed : ∀ i, IsClosed (A i))
    (hconc : ∀ i, ConcaveOn ℝ (Simplex N) (κ 0 i)) :
    (∀ u ∈ DControls A,
      (dBestResponse A κ u).Nonempty ∧ IsClosed (dBestResponse A κ u) ∧
        Convex ℝ (dBestResponse A κ u) ∧ dBestResponse A κ u ⊆ DControls A) ∧
    (∀ (un wn : ℕ → Matrix (Fin N) (Fin N) ℝ) (u w : Matrix (Fin N) (Fin N) ℝ),
      (∀ n, un n ∈ DControls A) → u ∈ DControls A → Tendsto un atTop (𝓝 u) →
      (∀ n, wn n ∈ dBestResponse A κ (un n)) → Tendsto wn atTop (𝓝 w) →
      w ∈ dBestResponse A κ u) := by
  have hrow : ∀ u ∈ DControls A, ∀ i, u i ∈ Simplex N := fun u hu i => hS.rows i (hu i)
  have hDclosed : IsClosed (DControls A) := by
    have : DControls A = ⋂ i, (fun u : Matrix (Fin N) (Fin N) ℝ => u i) ⁻¹' (A i) := by
      ext u; simp [DControls]
    rw [this]
    exact isClosed_iInter fun i => (hclosed i).preimage (continuous_apply i)
  have hlinc : ∀ (c : Fin N → ℝ), Continuous (fun α : Fin N → ℝ => ∑ j, c j * α j) := by
    intro c
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hGcont : ∀ u i, ContinuousOn (fun α => κ 0 i α + ∑ j, dH κ u j * α j) (Simplex N) :=
    fun u i => (hS.cont 0 i).add (hlinc _).continuousOn
  -- (5.4) turns membership in `Φ(u)` into a row-by-row maximisation
  have hchar : ∀ u ∈ DControls A, ∀ w, w ∈ dBestResponse A κ u ↔ w ∈ DControls A ∧
      ∀ i, ∀ u' ∈ DControls A, κ 0 i (u' i) + ∑ j, dH κ u j * u' i j ≤
        κ 0 i (w i) + ∑ j, dH κ u j * w i j := by
    intro u hu w
    constructor
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun i u' hu' => ?_⟩
      have := h i u' hu'
      rwa [display_5_4 hS hu' hu, display_5_4 hS hw hu] at this
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun i u' hu' => ?_⟩
      rw [display_5_4 hS hu' hu, display_5_4 hS hw hu]
      exact h i u' hu'
  refine ⟨fun u hu => ⟨?_, ?_, ?_, fun w hw => hw.1⟩, ?_⟩
  · -- nonempty: maximise each row over the compact set `A i`
    have hcomp : ∀ i, IsCompact (A i) := fun i =>
      (isCompact_stdSimplex ℝ (Fin N)).of_isClosed_subset (hclosed i) (hS.rows i)
    choose w hwA hwmax using fun i =>
      (hcomp i).exists_isMaxOn (hne i) ((hGcont u i).mono (hS.rows i))
    exact ⟨w, (hchar u hu w).2 ⟨hwA, fun i u' hu' => hwmax i (hu' i)⟩⟩
  · -- closed
    have : dBestResponse A κ u = DControls A ∩ ⋂ i, ⋂ u' ∈ DControls A,
        (DControls A ∩ (fun w => dConcatValue κ w u i) ⁻¹' Set.Ici (dConcatValue κ u' u i)) := by
      ext w
      simp only [dBestResponse, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Ici]
      constructor
      · rintro ⟨hw, h⟩; exact ⟨hw, fun i u' hu' => ⟨hw, h i u' hu'⟩⟩
      · rintro ⟨hw, h⟩; exact ⟨hw, fun i u' hu' => (h i u' hu').2⟩
    rw [this]
    refine hDclosed.inter (isClosed_iInter fun i => isClosed_biInter fun u' _ => ?_)
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hDclosed isClosed_Ici
    have hc : ContinuousOn
        (fun w : Matrix (Fin N) (Fin N) ℝ => κ 0 i (w i) + ∑ j, dH κ u j * w i j)
        (DControls A) :=
      (hGcont u i).comp (continuous_apply i).continuousOn (fun w hw => hrow w hw i)
    exact hc.congr fun w hw => display_5_4 hS hw hu i
  · -- convex: concavity of `κ(0,i,·)` and linearity of the rest
    intro w1 hw1 w2 hw2 a b ha hb hab
    rw [hchar u hu] at hw1 hw2 ⊢
    obtain ⟨hw1D, h1⟩ := hw1
    obtain ⟨hw2D, h2⟩ := hw2
    have hwD : a • w1 + b • w2 ∈ DControls A := fun i => hconv i (hw1D i) (hw2D i) ha hb hab
    refine ⟨hwD, fun i u' hu' => ?_⟩
    have hk := (hconc i).2 (hrow w1 hw1D i) (hrow w2 hw2D i) ha hb hab
    have e : (a • w1 + b • w2) i = a • w1 i + b • w2 i := rfl
    have hlin : ∑ j, dH κ u j * (a • w1 + b • w2) i j =
        a * ∑ j, dH κ u j * w1 i j + b * ∑ j, dH κ u j * w2 i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hlin, e]
    simp only [smul_eq_mul] at hk
    have i1 := mul_le_mul_of_nonneg_left (h1 i u' hu') ha
    have i2 := mul_le_mul_of_nonneg_left (h2 i u' hu') hb
    have : κ 0 i (u' i) + ∑ j, dH κ u j * u' i j =
        a * (κ 0 i (u' i) + ∑ j, dH κ u j * u' i j) +
          b * (κ 0 i (u' i) + ∑ j, dH κ u j * u' i j) := by
      rw [← add_mul, hab, one_mul]
    linarith
  · -- upper semicontinuity: pass to the limit using continuity of `H`
    intro un wn u w hun hu hlim hwn hwlim
    have hwnD : ∀ n, wn n ∈ DControls A := fun n => (hwn n).1
    have hwD : w ∈ DControls A := hDclosed.mem_of_tendsto hwlim (Eventually.of_forall hwnD)
    rw [hchar u hu]
    refine ⟨hwD, fun i u' hu' => ?_⟩
    have hH : ∀ j, Tendsto (fun n => dH κ (un n) j) atTop (𝓝 (dH κ u j)) := fun j =>
      ((continuity_of_h hS j) u hu).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hun⟩)
    have hrl : Tendsto (fun n => wn n i) atTop (𝓝 (w i)) :=
      ((continuous_apply i).tendsto w).comp hwlim
    have hrowlim : ∀ k, Tendsto (fun n => wn n i k) atTop (𝓝 (w i k)) := fun k =>
      ((continuous_apply k).tendsto (w i)).comp hrl
    have hκ : Tendsto (fun n => κ 0 i (wn n i)) atTop (𝓝 (κ 0 i (w i))) :=
      ((hS.cont 0 i) (w i) (hrow w hwD i)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hrl, Eventually.of_forall fun n => hrow (wn n) (hwnD n) i⟩)
    have hL : Tendsto (fun n => κ 0 i (u' i) + ∑ j, dH κ (un n) j * u' i j) atTop
        (𝓝 (κ 0 i (u' i) + ∑ j, dH κ u j * u' i j)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => (hH j).mul tendsto_const_nhds)
    have hR : Tendsto (fun n => κ 0 i (wn n i) + ∑ j, dH κ (un n) j * wn n i j) atTop
        (𝓝 (κ 0 i (w i) + ∑ j, dH κ u j * w i j)) :=
      hκ.add (tendsto_finsetSum _ fun j _ => (hH j).mul (hrowlim j))
    exact le_of_tendsto_of_tendsto' hL hR fun n =>
      ((hchar (un n) (hun n) (wn n)).1 (hwn n)).2 i u' hu'
