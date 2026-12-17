-- Prove2me | solution 1 for WhitneyEmbedding.countable_chart_representatives
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T23:02:32.7221+00:00
-- url     : https://prove2.me/submissions/bd3a169f-5d4b-4b0e-863f-f82fb8368993

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem solution (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G) :
    ∃ (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
      (V : ℕ → Set (EuclideanSpace ℝ (Fin n))),
      (∀ j, IsOpen (V j)) ∧ (∀ j, ContDiffOn ℝ ∞ (g j) (V j)) ∧
      ∀ x : M, ∃ j, ∃ a ∈ V j, g j a = G x ∧
        Set.range (fderiv ℝ (g j) a) =
          (Set.range (mfderiv (𝓡 n) (𝓡 N) G x) : Set (EuclideanSpace ℝ (Fin N))) := by
  classical
  by_cases hM : Nonempty M
  swap
  · exact ⟨fun _ => 0, fun _ => ∅, fun _ => isOpen_empty, fun _ => contDiffOn_empty,
      fun x => (hM ⟨x⟩).elim⟩
  -- countably many charts cover `M`
  obtain ⟨s, hsc, hsU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : M => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x => (chartAt _ x).open_source.mem_nhds (mem_chart_source _ x))
  have hcov : ∀ x : M, ∃ y ∈ s, x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    intro x
    have : x ∈ ⋃ y ∈ s, (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
      rw [hsU]; trivial
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp this
    exact ⟨y, hy, hxy⟩
  have hsne : s.Nonempty := by
    obtain ⟨x⟩ := hM
    obtain ⟨y, hy, -⟩ := hcov x
    exact ⟨y, hy⟩
  obtain ⟨p, hp⟩ := hsc.exists_eq_range hsne
  have hrange : Set.range (𝓡 n) = univ := ModelWithCorners.range_eq_univ _
  refine ⟨fun j => G ∘ (extChartAt (𝓡 n) (p j)).symm,
    fun j => (extChartAt (𝓡 n) (p j)).target,
    fun j => isOpen_extChartAt_target (p j), fun j => ?_, fun x => ?_⟩
  · exact contMDiffOn_iff_contDiffOn.mp
      ((hG.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (p j)) (fun _ _ => mem_univ _))
  · obtain ⟨y, hy, hxy⟩ := hcov x
    rw [hp] at hy
    obtain ⟨j, rfl⟩ := hy
    have hxs : x ∈ (extChartAt (𝓡 n) (p j)).source := by rwa [extChartAt_source]
    obtain ⟨a, ha_def⟩ : ∃ a, a = extChartAt (𝓡 n) (p j) x := ⟨_, rfl⟩
    have ha : a ∈ (extChartAt (𝓡 n) (p j)).target := ha_def ▸ (extChartAt _ _).map_source hxs
    have hsa : (extChartAt (𝓡 n) (p j)).symm a = x := ha_def ▸ (extChartAt _ _).left_inv hxs
    refine ⟨j, a, ha, congrArg G hsa, ?_⟩
    rw [← hsa]
    have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
        (extChartAt (𝓡 n) (p j)).symm a := by
      have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) ha
      rwa [hrange, mdifferentiableWithinAt_univ] at this
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) ha
    rw [hrange, mfderivWithin_univ] at hinv
    obtain ⟨eqv, heqv⟩ := hinv
    have hc := mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := 𝓡 n) (I'' := 𝓡 N) a
      (hG.mdifferentiableAt (x := (extChartAt (𝓡 n) (p j)).symm a) (by simp)) hmd
    have hsurj : Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
        (extChartAt (𝓡 n) (p j)).symm a) := by
      rw [← heqv]; exact eqv.surjective
    show Set.range (fderiv ℝ (G ∘ (extChartAt (𝓡 n) (p j)).symm) a) = _
    rw [← mfderiv_eq_fderiv, hc]
    refine Set.ext fun w => ⟨fun ⟨u, hu⟩ => ⟨_, hu⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨u, hu⟩ := hsurj v
    exact ⟨u, by
      change mfderiv (𝓡 n) (𝓡 N) G ((extChartAt (𝓡 n) (p j)).symm a)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (extChartAt (𝓡 n) (p j)).symm a u) = w
      rw [hu, hv]⟩
