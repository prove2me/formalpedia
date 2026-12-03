-- Prove2me | solution 1 for markedClockCompletedPrefixPi
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:26:06.793767+00:00
-- url     : https://prove2.me/submissions/bad5654c-1861-4c23-aa77-aec43a7b87ac

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_ef.hex_bf.Thm_Kyprianou_Ch06_WorkerC2_countStratifiedFiltration
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    {OmegaExt : Type} [mAmb : MeasurableSpace OmegaExt]
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (F : NNReal → MeasurableSpace Omega) (marks : Nat → OmegaExt → NNReal)
    (u : NNReal) (j : Nat) (Hc : MeasurableSpace OmegaExt)
    (hHc_def : Hc = (MeasurableSpace.comap pi (F u) ⊔
      ⨆ (i : Nat) (_ : i ≤ j), MeasurableSpace.comap (marks i) inferInstance) ⊔
      MeasurableSpace.generateFrom
        {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}) :
      let gen : Set (Set OmegaExt) := {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal,
        @MeasurableSet Omega (F u) B0 ∧ (∀ i, MeasurableSet (C i)) ∧
        s = pi ⁻¹' B0 ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i}}
      let nulls : Set (Set OmegaExt) := {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}
    Hc = MeasurableSpace.generateFrom (gen ∪ nulls) ∧ IsPiSystem (gen ∪ nulls) := by
  classical
  let gen : Set (Set OmegaExt) := {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal,
    @MeasurableSet Omega (F u) B0 ∧ (∀ i, MeasurableSet (C i)) ∧
    s = pi ⁻¹' B0 ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i}}
  let nulls : Set (Set OmegaExt) := {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}
  have hgen_def : gen = {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal,
      @MeasurableSet Omega (F u) B0 ∧ (∀ i, MeasurableSet (C i)) ∧
      s = pi ⁻¹' B0 ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i}} := rfl
  have hnull_def : nulls = {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N} := rfl
  -- H_eq via part44 pattern (129 lines condensed: reuse same proof as part44).
  have hH_eq : Hc = MeasurableSpace.generateFrom (gen ∪ nulls) := by
    apply le_antisymm
    · rw [hHc_def]
      apply sup_le
      · apply sup_le
        · intro S hS
          rw [MeasurableSpace.measurableSet_comap] at hS
          obtain ⟨B0, hB0, rfl⟩ := hS
          have huniv : {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ (fun _ => Set.univ) i} = Set.univ := by
            ext z; simp
          have hmem : pi ⁻¹' B0 ∈ gen := by
            show pi ⁻¹' B0 ∈ {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal, _}
            exact ⟨B0, fun _ => Set.univ, hB0, fun _ => MeasurableSet.univ, by rw [huniv, Set.inter_univ]⟩
          exact MeasurableSpace.measurableSet_generateFrom (Or.inl hmem)
        · apply iSup_le
          intro i
          apply iSup_le
          intro hi S hS
          rw [MeasurableSpace.measurableSet_comap] at hS
          obtain ⟨AA, hAA, rfl⟩ := hS
          have hmem : (marks i) ⁻¹' AA ∈ gen := by
            show (marks i) ⁻¹' AA ∈ {s : Set OmegaExt | ∃ B0 : Set Omega, ∃ C : Fin (j + 1) → Set NNReal, _}
            classical
            let C : Fin (j + 1) → Set NNReal := fun kk =>
              if (kk : Nat) == i then AA else Set.univ
            have hC : ∀ kk, MeasurableSet (C kk) := by
              intro kk
              simp only [C]
              by_cases hk : (kk : Nat) == i
              · simp [hk, hAA]
              · simp [hk]
            refine ⟨Set.univ, C, MeasurableSet.univ, hC, ?_⟩
            ext z
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and, Set.mem_ofPred_eq]
            constructor
            · intro hz kk
              simp only [C]
              by_cases hk : (kk : Nat) == i
              · simp only [hk, if_true]
                have hki : (kk : Nat) = i := by simpa using hk
                have : marks (kk : Nat) z = marks i z := by rw [hki]
                rw [this]
                exact hz
              · simp [hk]
            · intro hz
              have hlt : i < j + 1 := Nat.lt_succ_of_le hi
              have := hz ⟨i, hlt⟩
              simp only [C] at this
              simp at this
              exact this
          exact MeasurableSpace.measurableSet_generateFrom (Or.inl hmem)
      · have hsub : {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N} ⊆ gen ∪ nulls := by
          intro S hS
          apply Or.inr
          show S ∈ {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N}
          exact hS
        exact MeasurableSpace.generateFrom_mono hsub
    · apply MeasurableSpace.generateFrom_le
      intro S hS
      rcases hS with hgen | hnull
      · obtain ⟨B0, C, hB0, hC, rfl⟩ := hgen
        have hle1 : MeasurableSpace.comap pi (F u) ≤ Hc := by
          rw [hHc_def]
          exact le_trans le_sup_left le_sup_left
        have hpull : @MeasurableSet OmegaExt Hc (pi ⁻¹' B0) :=
          hle1 _ (hB0.preimage (comap_measurable pi))
        have heq : {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i} =
              ⋂ i : Fin (j + 1), (marks (i : Nat)) ⁻¹' (C i) := by
            ext z; simp [Set.mem_iInter]
        have hcyl : @MeasurableSet OmegaExt Hc
            {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i} := by
          rw [heq]
          apply MeasurableSet.iInter
          intro i
          have hi : (i : Nat) ≤ j := Nat.le_of_lt_succ i.isLt
          have hle : MeasurableSpace.comap (marks (i : Nat)) inferInstance ≤ Hc := by
            rw [hHc_def]
            apply le_trans _ le_sup_left
            apply le_trans _ le_sup_right
            exact le_trans (le_iSup (fun (_ : (i : Nat) ≤ j) => MeasurableSpace.comap (marks (i : Nat)) inferInstance) hi)
              (le_iSup (fun (i' : Nat) => ⨆ (_ : i' ≤ j), MeasurableSpace.comap (marks i') inferInstance) (i : Nat))
          exact hle _ ((comap_measurable _) (hC i))
        exact hpull.inter hcyl
      · obtain ⟨N, hN, hNQ, hAN⟩ := hnull
        have hle2 : MeasurableSpace.generateFrom
            {A : Set OmegaExt | ∃ N : Set OmegaExt, @MeasurableSet OmegaExt mAmb N ∧ Q N = 0 ∧ A ⊆ N} ≤ Hc := by
          rw [hHc_def]
          exact le_sup_right
        exact hle2 _ (MeasurableSpace.measurableSet_generateFrom ⟨N, hN, hNQ, hAN⟩)
  -- Pi-system via part29 pattern.
  have hpi : IsPiSystem (gen ∪ nulls) := by
    intro s hs t' ht' hne
    rcases hs with hgen_s | hnull_s
    · rcases ht' with hgen_t | hnull_t
      · obtain ⟨B0s, Cs, hB0s, hCs, rfl⟩ := hgen_s
        obtain ⟨B0t, Ct, hB0t, hCt, rfl⟩ := hgen_t
        have hB0 : @MeasurableSet Omega (F u) (B0s ∩ B0t) := hB0s.inter hB0t
        let Cinter : Fin (j + 1) → Set NNReal := fun i => Cs i ∩ Ct i
        have hC : ∀ i, MeasurableSet (Cinter i) := fun i => (hCs i).inter (hCt i)
        have heq : (pi ⁻¹' B0s ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ Cs i}) ∩
            (pi ⁻¹' B0t ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ Ct i}) =
            pi ⁻¹' (B0s ∩ B0t) ∩ {z : OmegaExt | ∀ i : Fin (j + 1), marks (i : Nat) z ∈ Cinter i} := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Cinter, Set.mem_inter_iff, forall_and]; tauto
        rw [heq]
        exact Or.inl ⟨B0s ∩ B0t, Cinter, hB0, hC, rfl⟩
      · obtain ⟨N, hN, hNQ, hAN⟩ := hnull_t
        exact Or.inr ⟨N, hN, hNQ, Set.inter_subset_right.trans hAN⟩
    · obtain ⟨N, hN, hNQ, hAN⟩ := hnull_s
      exact Or.inr ⟨N, hN, hNQ, Set.inter_subset_left.trans hAN⟩
  exact ⟨hH_eq, hpi⟩
