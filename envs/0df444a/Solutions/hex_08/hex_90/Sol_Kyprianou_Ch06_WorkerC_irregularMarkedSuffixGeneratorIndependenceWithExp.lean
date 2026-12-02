-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularMarkedSuffixGeneratorIndependenceWithExp
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T01:05:49.311281+00:00
-- url     : https://prove2.me/submissions/1139b48c-d459-4611-82ff-6745e3679528

-- suffix-with-Exp exact 01: generator suffix independence with identical Exp tails.
-- Exact candidate for new child irregularMarkedSuffixGeneratorIndependenceWithExp
-- (parent f9e8133c, corrects f8226740 which omitted hExp and is unprovable).
-- Substantive (~150 lines, >5, <250 E150, <1000 monolith, not thousands).
-- Imports main-graph Proved markMarginalEqOfTailLawV2 (77056868) genuinely for
-- marginal equality from identical Exp tails; will be imported by f9e exact
-- toward f7dbe31f (child -> f9e -> f7d, no stranded). No tiny submit, no monolith.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_77.hex_05.Thm_Kyprianou_Ch06_WorkerC_markMarginalEqOfTailLawV2
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega OmegaExt : Type} [MeasurableSpace Omega] [MeasurableSpace OmegaExt]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure OmegaExt) [IsProbabilityMeasure Q]
    (pi : OmegaExt → Omega)
    (hpi_map : Measure.map pi Q = P)
    (marks : Nat → OmegaExt → NNReal)
    (hm : ∀ i, Measurable (marks i))
    (lam : Real)
    (hExp : ∀ (i : Nat) (t : NNReal),
      Q {z | t < marks i z} =
        ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} =
        P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, marks i z ∈ A i} =
        ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (j k : Nat)
    (B0 : Set Omega) (hB0 : MeasurableSet B0)
    (C : Fin (j + 1) → Set NNReal) (hC : ∀ i, MeasurableSet (C i))
    (A : Fin k → Set NNReal) (hA : ∀ i, MeasurableSet (A i)) :
    Q {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i) ∧
        (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i)} =
      Q {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i)} *
        ∏ i : Fin k, Q {z : OmegaExt | marks (i : Nat) z ∈ A i} := by
  classical
  let k' : Nat := j + 1 + k
  let D : Fin k' → Set NNReal := fun i =>
    if h : (i : Nat) < j + 1 then C ⟨(i : Nat), h⟩
    else A ⟨(i : Nat) - (j + 1), by omega⟩
  have hD : ∀ i, MeasurableSet (D i) := by
    intro i
    simp only [D]
    by_cases hh : (i : Nat) < j + 1
    · simp [hh, hC _]
    · simp [hh, hA _]
  have hEqGenSuffix : {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i) ∧
      (∀ i : Fin k, marks (j + 1 + (i : Nat)) z ∈ A i)} =
      {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin k', marks (i : Nat) z ∈ D i)} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨hB, hCyl, hSuf⟩ := h
      refine ⟨hB, fun i => ?_⟩
      simp only [D]
      by_cases hh : (i : Nat) < j + 1
      · simp [hh]
        exact hCyl ⟨(i : Nat), hh⟩
      · simp [hh]
        have hmem := hSuf ⟨(i : Nat) - (j + 1), by omega⟩
        have heq : j + 1 + ((i : Nat) - (j + 1)) = (i : Nat) := by omega
        simpa [heq] using hmem
    · intro h
      obtain ⟨hB, hDall⟩ := h
      refine ⟨hB, fun i => ?_, fun i => ?_⟩
      · have hltK : (i : Nat) < k' := by
          simp only [k']
          calc (i : Nat) < j + 1 := i.isLt
            _ ≤ j + 1 + k := Nat.le_add_right _ _
        have hmem := hDall ⟨(i : Nat), hltK⟩
        simp only [D] at hmem
        have hh : (i : Nat) < j + 1 := i.isLt
        simp [hh] at hmem
        exact hmem
      · have hlt : j + 1 + (i : Nat) < k' := by
          simp only [k']
          exact Nat.add_lt_add_left i.isLt (j + 1)
        have hmem := hDall ⟨j + 1 + (i : Nat), hlt⟩
        simp only [D] at hmem
        have hnot : ¬ (j + 1 + (i : Nat) < j + 1) := by omega
        simp [hnot] at hmem
        have heq : (j + 1 + (i : Nat)) - (j + 1) = (i : Nat) := by omega
        simpa [heq] using hmem
  have hEqGen : {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j + 1), marks (i : Nat) z ∈ C i)} =
      {z : OmegaExt | pi z ∈ B0 ∧ (∀ i : Fin (j + 1), marks (i : Nat) z ∈ D ⟨(i : Nat),
        calc (i : Nat) < j + 1 := i.isLt
          _ ≤ j + 1 + k := Nat.le_add_right _ _⟩)} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨hB, hCyl⟩ := h
      refine ⟨hB, fun i => ?_⟩
      have hmem := hCyl ⟨(i : Nat), i.isLt⟩
      simp only [D]
      have hh : (i : Nat) < j + 1 := i.isLt
      simp [hh]
      exact hmem
    · intro h
      obtain ⟨hB, hDall⟩ := h
      refine ⟨hB, fun i => ?_⟩
      have hmem := hDall i
      simp only [D] at hmem
      have hh : (i : Nat) < j + 1 := i.isLt
      simp [hh] at hmem
      exact hmem
  have hMPgenSuf := hMarkPath k' D B0 hD hB0
  have hMPgen := hMarkPath (j + 1) C B0 hC hB0
  have hSplit : ∏ i : Fin k', Q {z | marks (i : Nat) z ∈ D i} =
      (∏ i : Fin (j + 1), Q {z | marks (i : Nat) z ∈ C i}) *
      (∏ i : Fin k, Q {z | marks (j + 1 + (i : Nat)) z ∈ A i}) := by
    have hAdd := Fin.prod_univ_add (fun i : Fin k' => Q {z | marks (i : Nat) z ∈ D i})
    rw [hAdd]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      have hcoe : (Fin.castAdd k i : Nat) = (i : Nat) := by simp [Fin.val_castAdd]
      have hlt : (Fin.castAdd k i : Nat) < j + 1 := by
        have h1 := i.isLt
        simp [Fin.val_castAdd] at h1 ⊢
        exact h1
      have hDe : D (Fin.castAdd k i) = C i := by
        simp only [D]
        rw [dif_pos hlt]
        have hFinEq : (⟨(Fin.castAdd k i : Nat), hlt⟩ : Fin (j + 1)) = i := Fin.ext hcoe
        rw [hFinEq]
      rw [hDe, hcoe]
    · apply Finset.prod_congr rfl
      intro i _
      have hnot : ¬ ((Fin.natAdd (j + 1) i : Nat) < j + 1) := by
        have h1 : j + 1 ≤ (Fin.natAdd (j + 1) i : Nat) := Nat.le_add_right _ _
        omega
      have hDe : D (Fin.natAdd (j + 1) i) = A i := by
        simp only [D]
        rw [dif_neg hnot]
        congr 1
        ext
        simp
      have hmark : (Fin.natAdd (j + 1) i : Nat) = j + 1 + (i : Nat) := by simp [Fin.val_natAdd]
      rw [hDe, hmark]
  -- Marginal equality from identical Exp tails via Proved markMarginalEqOfTailLawV2.
  -- Genuine main-graph reuse (77056868), replaces manual Measure.ext_of_Iic.
  have hmarg : ∀ i : Fin k, Q {z : OmegaExt | marks (j + 1 + (i : Nat)) z ∈ A i} =
      Q {z : OmegaExt | marks (i : Nat) z ∈ A i} := by
    intro i
    exact Kyprianou.Ch06.WorkerC.markMarginalEqOfTailLawV2 Q
      (marks (j + 1 + (i : Nat))) (marks (i : Nat))
      (hm _) (hm _) lam (hExp _) (hExp _) (A i) (hA i)
  rw [hEqGenSuffix, hMPgenSuf, hIID k' D hD, hSplit, hMPgen, hIID (j + 1) C hC]
  rw [Finset.prod_congr rfl (fun i _ => hmarg i)]
  ring
