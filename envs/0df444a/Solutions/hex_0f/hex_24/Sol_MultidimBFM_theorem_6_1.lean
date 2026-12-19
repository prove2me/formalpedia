-- Prove2me | solution 1 for MultidimBFM.theorem_6_1
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:22.952593+00:00
-- url     : https://prove2.me/submissions/d5e7d845-e9e7-469d-b640-0d6d8c9de925

import Mathlib
import Definitions.hex_77.hex_78.Def_MultidimBFM_Section6
open MultidimBFM
open Finset

open Finset

private abbrev own : Fin 3 → Fin 3 := id
private abbrev w : Split 3 := ![true, true, false]
private noncomputable def a : Fin 3 → ℝ := ![1, 1, 3]
private noncomputable def itemVal (S : Finset (Fin 3)) : ℝ := ∑ e ∈ S, a e
private noncomputable def cost (i : Fin 3) (t : ℝ) : CostFn 3 :=
  fun S => if i ∈ S then t else 0
private noncomputable def cls (i : Fin 3) : Set (CostFn 3) :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ (i = 2 → t = 0) ∧ f = cost i t}
private noncomputable def base : Profile 3 3 := fun i => cost i (if i = 0 then 1 else 0)
private noncomputable def alt : Profile 3 3 := Function.update base 1 (cost 1 (1 / 2))

private theorem grp (i : Fin 3) : G own i = {i} := by
  ext j
  simp [G, own]

private theorem hclass : IsCostClass own cls := by
  rintro i _ ⟨t, ht, _, rfl⟩
  refine ⟨fun S => ?_, by simp [cost], ?_⟩
  · simp [grp, cost]
  · intro S T hst
    by_cases hi : i ∈ S
    · simp [cost, hi, hst hi]
    · simp only [cost, if_neg hi]; split <;> first | exact ht | exact le_rfl

private theorem hbase : InClass cls base := by
  intro i
  refine ⟨if i = 0 then 1 else 0, by split <;> norm_num, ?_, rfl⟩
  rintro rfl
  exact if_neg (by decide)

private theorem hdev : cost 1 (1 / 2) ∈ cls 1 :=
  ⟨1 / 2, by norm_num, by decide +revert, rfl⟩

private theorem hAlt : InClass cls alt := by
  intro i
  by_cases hi : i = 1
  · subst i
    simpa [alt] using hdev
  · simpa [alt, hi] using hbase i

private theorem smallLP (c : Profile 3 3) (hc : InClass cls c) : submodV1 own itemVal 1 c w = 3 := by
  have hu : U1 own w = {2} := by decide
  have hc2 : c 2 = cost 2 0 := by
    obtain ⟨t, _, ht, he⟩ := hc 2
    rw [he, ht rfl]
  have hz (i : Fin 3) : c i ∅ = 0 := (hclass i _ (hc i)).2.1
  have ht : totalCost own c {2} = 0 := by
    norm_num [totalCost, Fin.sum_univ_succ, grp, hc2, hz, cost, Finset.singleton_inter,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  rw [submodV1, hu, lpStar]
  apply IsGreatest.csSup_eq
  constructor
  · let x : Finset (Fin 3) → ℝ := fun S => if S = {2} then 1 else 0
    refine ⟨x, ⟨fun S => by unfold x; split <;> norm_num, ?_, ?_, ?_⟩, ?_⟩
    · intro S h
      exact if_neg (show S ≠ {2} from fun hh => h (by rw [hh]))
    · simp [x, mul_ite, ht]
    · simp [x]
    · simp [x, mul_ite, itemVal, a]
  · rintro _ ⟨x, hx, rfl⟩
    calc
      _ ≤ ∑ S, 3 * x S := by
        apply sum_le_sum
        intro S _
        by_cases hS : S ⊆ ({2} : Finset (Fin 3))
        · apply mul_le_mul_of_nonneg_right _ (hx.1 S)
          rcases subset_singleton_iff.mp hS with rfl | rfl
          · norm_num [itemVal]
          · rw [itemVal, sum_singleton]
            exact le_rfl
        · simp [hx.2.1 S hS]
      _ ≤ 3 := by rw [← mul_sum]; linarith [hx.2.2.2]

private noncomputable def chooseD (ω : Split 3) (i : Fin 3) (T : Finset (Fin 3))
    (c : Profile 3 3) : Finset (Fin 3) :=
  let gain := itemVal ({i} ∪ T) - itemVal T - (1 / 3) * submodV1 own itemVal 1 c ω / 1 * c i {i}
  if 0 < gain ∨ (gain = 0 ∧ c 1 {1} = 0) then {i} else ∅

private theorem selOK : IsSubmodDSel own cls itemVal 1 (1 / 3) chooseD := by
  intro ω i T c hc _
  have hz := (hclass i _ (hc i)).2.1
  rw [grp]
  constructor
  · unfold chooseD
    dsimp only
    split <;> simp
  · intro S hS
    rcases subset_singleton_iff.mp hS with rfl | rfl <;>
      unfold chooseD <;> dsimp only <;> split <;>
      simp_all only [empty_union, hz, mul_zero, sub_zero, le_refl] <;> grind

theorem solution : ¬ (∀ {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hmono : IsMonotone v)
    (hsubm : IsSubmodular v) (B : ℝ) (hB : 0 < B)
    (dsel : Split k → Fin k → Finset (Fin n) → Profile n k → Finset (Fin n))
    (hdsel : IsSubmodDSel owner C v B (1 / 3) dsel),
    (FinMixMech.mk (fun _ : Split k => 1 / 2 ^ k)
        (submodMech owner v B (1 / 3) dsel)).IsUniversallyBF owner C B ∧
      ∀ c, InClass C c →
        optBench owner v B c / 48 - fmax (univ : Finset (Fin k)) (fun i => v (G owner i)) / 4 ≤
          (FinMixMech.mk (fun _ : Split k => 1 / 2 ^ k)
            (submodMech owner v B (1 / 3) dsel)).expValue v c) := by
  intro h
  have ha (i : Fin 3) : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  have hv : IsValuation itemVal := ⟨by simp [itemVal], fun _ => sum_nonneg fun i _ => ha i⟩
  have hm : IsMonotone itemVal := fun _ _ hst => sum_le_sum_of_subset_of_nonneg hst
    (fun i _ _ => ha i)
  have hs : IsSubmodular itemVal := by
    intro S T
    unfold itemVal
    rw [add_comm, sum_union_inter]
  have ht := ((h (by decide : 0 < 3) own cls hclass itemVal hv hm hs 1 one_pos chooseD selOK).1.2
    w (by norm_num)).1 base hbase 1 _ hdev
  have h0 : chooseD w 0 ∅ base = {0} := by
    simp only [chooseD, smallLP base hbase]
    norm_num [base, cost, itemVal, a]
  have h1 : chooseD w 0 ∅ alt = ∅ := by
    simp only [chooseD, smallLP alt hAlt]
    norm_num [alt, base, cost, itemVal, a, Function.update]
  have h2 : chooseD w 1 ∅ alt = {1} := by
    simp only [chooseD, smallLP alt hAlt]
    norm_num [alt, base, cost, itemVal, a, Function.update]
  change (submodMech own itemVal 1 (1 / 3) chooseD w).utility own 1 (base 1) alt ≤ _ at ht
  have hlist : List.finRange 3 = [0, 1, 2] := by decide
  have hw0 : w 0 = true := rfl
  have hw1 : w 1 = true := rfl
  have hw2 : w 2 = false := rfl
  have hv0 : itemVal {0} = 1 := by norm_num [itemVal, a]
  have hv1 : itemVal {1} = 1 := by norm_num [itemVal, a]
  have hv2 : itemVal ({0} ∪ {1}) = 2 := by norm_num [itemVal, a]
  have hb : base 1 = cost 1 0 := rfl
  norm_num [DetMech.utility, submodMech, submodRun, hlist, submodStep, hw0, hw1, hw2,
    smallLP base hbase, smallLP alt hAlt, h0, h1, h2, grp, hv0, hv1, hv2, hb, cost, itemVal, a,
    Finset.singleton_inter] at ht
