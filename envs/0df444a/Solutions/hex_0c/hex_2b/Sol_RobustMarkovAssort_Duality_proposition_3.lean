-- Prove2me | solution 1 for RobustMarkovAssort.Duality.proposition_3
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:17.881371+00:00
-- url     : https://prove2.me/submissions/8180d8a7-34aa-4ef8-beba-ac3f9d44c1e9

import Definitions.hex_e9.hex_92.Def_RobustMarkovAssort_Duality_MCPrograms

open RobustMarkovAssort.Duality

private def counterModel : MCUncertainty 1 where
  r := fun _ => 1
  r_nonneg := by intro i; norm_num
  arrivals := {l | 0 < l 0 ∧ l 0 < 1}
  arrivals_nonempty := ⟨fun _ => 1 / 2, by constructor <;> norm_num⟩
  rows := fun _ => {0}
  rows_nonempty := by intro i; exact ⟨0, by simp⟩
  rows_nonneg := by
    intro i q hq j
    have hq' : q = 0 := by simpa using hq
    simp [hq']
  rows_diag := by
    intro i q hq
    have hq' : q = 0 := by simpa using hq
    simp [hq']
  rows_subprob := by
    intro i q hq
    have hq' : q = 0 := by simpa using hq
    simp [hq']

private theorem counter_positive : MCPositive counterModel := by
  intro l hl i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa [hi] using hl.1

private theorem counter_strict : Assumption2 counterModel := by
  refine ⟨counter_positive, ?_⟩
  intro i q hq
  have hq' : q = 0 := by simpa [counterModel] using hq
  simp [hq']

private theorem counter_scenario {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ((fun _ : Fin 1 => a), (0 : Mat 1)) ∈ (specialization counterModel).U := by
  exact ⟨⟨ha, ha1⟩, by intro i; change (0 : Mat 1) i = 0; rfl⟩

private theorem counter_row (u : Vec 1 × Mat 1) (i : Fin 1) :
    rowExpression (specialization counterModel) u (fun _ => 1) i = 0 := by
  fin_cases i
  simp [rowExpression, specialization]

private theorem counter_row_min (i : Fin 1) :
    RowMin (specialization counterModel) (fun _ => 1) i 0 := by
  constructor
  · refine ⟨((fun _ : Fin 1 => 1 / 2), (0 : Mat 1)),
      counter_scenario (by norm_num) (by norm_num), ?_⟩
    exact counter_row _ i
  · rintro z ⟨u, hu, rfl⟩
    change 0 ≤ rowExpression (specialization counterModel) u (fun _ => 1) i
    rw [counter_row]

private theorem counter_dual :
    SeparatedDual (specialization counterModel) (fun _ => 1) := by
  refine ⟨?_, fun i => ⟨0, counter_row_min i, by norm_num⟩⟩
  intro i
  exact le_rfl

private theorem counter_no_weight_min (z : ℝ) :
    ¬ WeightMin (specialization counterModel) (fun _ => 1) z := by
  rintro ⟨⟨u, hu, hz⟩, hleast⟩
  have hp : 0 < u.1 0 := hu.1.1
  have hp1 : u.1 0 < 1 := hu.1.2
  have hz' : u.1 0 = z := by simpa [specialization] using hz
  have hh : 0 < u.1 0 / 2 := by linarith
  have hh1 : u.1 0 / 2 < 1 := by linarith
  have hsmall : u.1 0 / 2 ∈
      (fun v => ∑ i, (specialization counterModel).lam v i * (1 : ℝ)) ''
        (specialization counterModel).U := by
    refine ⟨((fun _ : Fin 1 => u.1 0 / 2), (0 : Mat 1)), counter_scenario hh hh1, ?_⟩
    simp [specialization]
  have hbound := hleast hsmall
  linarith

private theorem counter_balance :
    SeparatedBalance (specialization counterModel) Finset.univ (fun _ => 1) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rfl
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim

theorem solution : ¬ (∀ {n : ℕ} (M : MCUncertainty n),
    Assumption2 M → Assumption6 (specialization M)) := by
  intro h
  obtain ⟨z, hz⟩ := (h counterModel counter_strict Finset.univ).1 _ counter_balance
  exact counter_no_weight_min z hz
