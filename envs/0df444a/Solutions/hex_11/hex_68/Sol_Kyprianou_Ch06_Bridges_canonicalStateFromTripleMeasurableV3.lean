-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalStateFromTripleMeasurableV3
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:05.869158+00:00
-- url     : https://prove2.me/submissions/d782e86e-7cbe-45c7-99a2-9a9d105b816f

import Mathlib
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3

open MeasureTheory Set
open Kyprianou.Ch06 Kyprianou.Ch06.Bridges

private def countableCoordinateSigma (ι β : Type*) : MeasurableSpace (ι → β) where
  MeasurableSet' s := ∃ J : Set ι, J.Countable ∧
    ∀ f g : ι → β, (∀ i ∈ J, f i = g i) → (f ∈ s ↔ g ∈ s)
  measurableSet_empty := ⟨∅, Set.countable_empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro s ⟨J, hJ, h⟩
    refine ⟨J, hJ, ?_⟩
    intro f g hfg
    exact not_congr (h f g hfg)
  measurableSet_iUnion := by
    intro s hs
    choose J hJ h using hs
    refine ⟨⋃ n, J n, Set.countable_iUnion hJ, ?_⟩
    intro f g hfg
    simp only [Set.mem_iUnion]
    exact exists_congr fun n =>
      h n f g (fun i hi => hfg i (Set.mem_iUnion.mpr ⟨n, hi⟩))

private theorem pi_le_countableCoordinateSigma {ι β : Type*} [MeasurableSpace β] :
    (inferInstance : MeasurableSpace (ι → β)) ≤ countableCoordinateSigma ι β := by
  change (⨆ i : ι, MeasurableSpace.comap (fun f : ι → β => f i) inferInstance) ≤ _
  refine iSup_le fun i s hs => ?_
  rcases hs with ⟨u, hu, rfl⟩
  refine ⟨{i}, Set.countable_singleton i, ?_⟩
  intro f g hfg
  change f i ∈ u ↔ g i ∈ u
  rw [hfg i (by simp)]

theorem solution : ¬ Measurable canonicalStateFromTripleV3 := by
  classical
  intro h
  have hhead := measurable_fst.comp h
  change Measurable (fun g : NNReal → ℝ × ℝ × NNReal =>
    ⨆ t : NNReal, ((g t).2.2 : WithTop NNReal)) at hhead
  let S : Set (NNReal → ℝ × ℝ × NNReal) :=
    {g | (⨆ t : NNReal, ((g t).2.2 : WithTop NNReal)) = 0}
  have hS : MeasurableSet S := hhead (measurableSet_singleton 0)
  have hSc : MeasurableSet[countableCoordinateSigma NNReal (ℝ × ℝ × NNReal)] S :=
    pi_le_countableCoordinateSigma S hS
  obtain ⟨J, hJ, hdepends⟩ := hSc
  have he : Function.Injective (fun r : ℝ =>
      (⟨Real.exp r, (Real.exp_pos r).le⟩ : NNReal)) := by
    intro r s hrs
    exact Real.exp_injective (congrArg (fun z : NNReal => (z : ℝ)) hrs)
  haveI : Uncountable NNReal := he.uncountable
  have hex : ∃ t : NNReal, t ∉ J := by
    by_contra! hfull
    have hJU : J = Set.univ := by
      ext t
      simp [hfull t]
    rw [hJU] at hJ
    exact Set.not_countable_univ hJ
  obtain ⟨t, ht⟩ := hex
  let f0 : NNReal → ℝ × ℝ × NNReal := fun _ => (0, 0, 0)
  let f1 : NNReal → ℝ × ℝ × NNReal := Function.update f0 t (0, 0, 1)
  have hagree : ∀ i ∈ J, f0 i = f1 i := by
    intro i hi
    have hit : i ≠ t := by
      intro hit
      subst i
      exact ht hi
    simp only [f1, Function.update_of_ne hit]
  have hzero : f0 ∈ S := by
    change (⨆ _ : NNReal, (0 : WithTop NNReal)) = 0
    exact iSup_const
  have hone : (⨆ i : NNReal, ((f1 i).2.2 : WithTop NNReal)) = 0 :=
    (hdepends f0 f1 hagree).mp hzero
  have hle := le_iSup (fun i : NNReal => ((f1 i).2.2 : WithTop NNReal)) t
  rw [hone] at hle
  simpa [f1] using hle
