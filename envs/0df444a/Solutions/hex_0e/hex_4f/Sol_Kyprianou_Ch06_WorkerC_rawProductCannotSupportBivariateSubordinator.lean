-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.rawProductCannotSupportBivariateSubordinator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:15:41.103138+00:00
-- url     : https://prove2.me/submissions/c9517638-3b66-4031-8e2c-81b88c08315e

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Countable.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Defs
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open scoped NNReal
open MeasureTheory Set
set_option autoImplicit false

@[instance_reducible] def pairPathCoordinateSpace
    (I E K : Type) : MeasurableSpace ((I → E) × K) where
  MeasurableSet' A := ∃ S : Set I, S.Countable ∧
    ∀ x y : (I → E) × K, x.2 = y.2 →
      (∀ i ∈ S, x.1 i = y.1 i) → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨∅, Set.countable_empty, by simp⟩
  measurableSet_compl A h := by
    obtain ⟨S, hS, h⟩ := h
    exact ⟨S, hS, fun x y hk hxy => by
      simpa only [Set.mem_compl_iff] using not_congr (h x y hk hxy)⟩
  measurableSet_iUnion A h := by
    classical
    choose S hS hdep using h
    refine ⟨⋃ n, S n, Set.countable_iUnion hS, ?_⟩
    intro x y hk hxy
    simp only [Set.mem_iUnion]
    exact exists_congr fun n => hdep n x y hk
      (fun i hi => hxy i (Set.mem_iUnion.mpr ⟨n, hi⟩))

theorem pairPathCountableCoordinates
    (I E K : Type) [MeasurableSpace E] [MeasurableSpace K]
    (A : Set ((I → E) × K)) (hA : MeasurableSet A) :
    ∃ S : Set I, S.Countable ∧
      ∀ x y : (I → E) × K, x.2 = y.2 →
        (∀ i ∈ S, x.1 i = y.1 i) → (x ∈ A ↔ y ∈ A) := by
  have hp : MeasurableSpace.comap (Prod.fst : (I → E) × K → I → E)
      (MeasurableSpace.pi : MeasurableSpace (I → E)) ≤
      pairPathCoordinateSpace I E K := by
    unfold MeasurableSpace.pi
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.le_def]
    intro B hB
    obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    obtain ⟨V, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
    refine ⟨{i}, Set.countable_singleton i, ?_⟩
    intro x y hk hxy
    change x.1 i ∈ V ↔ y.1 i ∈ V
    rw [hxy i (Set.mem_singleton i)]
  have hk : MeasurableSpace.comap (Prod.snd : (I → E) × K → K)
      inferInstance ≤ pairPathCoordinateSpace I E K := by
    rw [MeasurableSpace.le_def]
    intro B hB
    obtain ⟨T, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    refine ⟨∅, Set.countable_empty, ?_⟩
    intro x y he _
    change x.2 ∈ T ↔ y.2 ∈ T
    rw [he]
  have hle : (inferInstance : MeasurableSpace ((I → E) × K)) ≤
      pairPathCoordinateSpace I E K := by
    change _ ⊔ _ ≤ _
    exact sup_le hp hk
  exact MeasurableSpace.le_def.mp hle A hA

theorem solution
    (Q : Measure ((NNReal → NNReal × NNReal) × NNReal))
    [IsProbabilityMeasure Q] :
    ¬ Kyprianou.Ch06.IsBivariateSubordinator Q (fun t z => z.1 t) := by
  classical
  intro h
  have hm := h.2.2.1
  obtain ⟨N, hN, hNm, hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hm)
  obtain ⟨S,hS,hdep⟩ := pairPathCountableCoordinates NNReal (NNReal × NNReal) NNReal N hNm
  let f : ℝ → NNReal := fun x => ⟨Real.exp x, (Real.exp_pos x).le⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Real.exp_injective (congrArg Subtype.val h)
  letI : Uncountable NNReal := hf.uncountable
  have hSuniv : S ≠ Set.univ := fun he => Set.not_countable_univ (he ▸ hS)
  obtain ⟨t,ht⟩ : ∃ t, t ∉ S := by
    by_contra! ha
    exact hSuniv (Set.eq_univ_of_forall ha)
  have hne : t + 1 ≠ t := ne_of_gt (lt_add_of_pos_right t zero_lt_one)
  have hfull : N = Set.univ := by
    ext x
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    let v : NNReal × NNReal := ((x.1 (t+1)).1 + 1, 0)
    let y : (NNReal → NNReal × NNReal) × NNReal :=
      (Function.update x.1 t v, x.2)
    have hy : y ∈ {z | ¬ (Monotone (fun r : NNReal => (z.1 r).1) ∧
        Monotone (fun r : NNReal => (z.1 r).2))} := by
      intro hall
      have hbad := hall.1 (show t ≤ t + 1 from le_of_lt (lt_add_of_pos_right t zero_lt_one))
      change (Function.update x.1 t v t).1 ≤ (Function.update x.1 t v (t+1)).1 at hbad
      rw [Function.update_self, Function.update_of_ne hne] at hbad
      exact (not_le_of_gt (lt_add_of_pos_right _ zero_lt_one)) hbad
    have hxy : ∀ i ∈ S, x.1 i = y.1 i := by
      intro i hi
      have hn : i ≠ t := fun he => ht (he ▸ hi)
      exact (Function.update_of_ne hn v x.1).symm
    exact (hdep x y rfl hxy).mpr (hN hy)
  rw [hfull, measure_univ] at hNz
  exact one_ne_zero hNz
