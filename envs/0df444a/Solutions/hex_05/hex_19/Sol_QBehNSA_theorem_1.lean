-- Prove2me | solution 1 for QBehNSA.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:34.414152+00:00
-- url     : https://prove2.me/submissions/c416c99a-34a5-4de4-a1f1-46bf2ad88d21

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_0c.hex_19.Def_QBehNSA_LocalSet
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic
import Theorems.hex_2d.hex_66.Thm_QBehNSA_theorem_S7
import Theorems.hex_9b.hex_e1.Thm_QBehNSA_proposition_S9
import Theorems.hex_99.hex_d9.Thm_QBehNSA_proposition_S12
import Theorems.hex_95.hex_55.Thm_QBehNSA_lemma_S4

open QBehNSA
/-- Every interval `(β, 2)` with `β ≥ 1` contains a point not of the form `2 − 2/m`. -/
private lemma t1_gap (β : ℝ) (hβ1 : 1 < β) (hβ2 : β < 2) :
    ∃ α : ℝ, β < α ∧ α < 2 ∧ ¬ ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  have hpos : 0 < 2 - β := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - β))
  have hnpos : (0 : ℝ) < 2 * n + 1 := by positivity
  refine ⟨2 - 4 / (2 * (n : ℝ) + 1), ?_, ?_, ?_⟩
  · have h2 : 4 / (2 * (n : ℝ) + 1) < 2 - β := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hpos] at hn
      nlinarith
    linarith
  · have : 0 < 4 / (2 * (n : ℝ) + 1) := div_pos (by norm_num) hnpos
    linarith
  · rintro ⟨k, hk3, hk⟩
    have hkpos : (0 : ℝ) < k := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    have hkey : (2 * (n : ℝ) + 1) = 2 * k := by
      have h4 : 4 / (2 * (n : ℝ) + 1) = 2 / (k : ℝ) := by linarith
      field_simp at h4
      linarith
    have hnat : 2 * n + 1 = 2 * k := by exact_mod_cast hkey
    omega

/-- **Theorem 1 (Exact intersection and local obstruction).** arXiv:2609.18865v1, Theorem 1,
p. 2, Eq. (4). In the four-input, binary-output scenario, for each `t ∈ {q, qa, qc}`:
`{α ∈ (1, 2) : p_α ∈ C_t} = {2 − 2/m : m = 3, 4, …}`; consequently `C_t` is not semialgebraic over
`ℝ`; moreover `C_t` is not semianalytic at the classical behavior `p₂` (and `p₂` is classical
local). -/
theorem solution :
    (∀ t : Model,
      {α : ℝ | 1 < α ∧ α < 2 ∧ curve α ∈ Cmodel t (Fin 4) (Fin 4)} =
          {α : ℝ | ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ)} ∧
        ¬ IsSemialgebraic (Cmodel t (Fin 4) (Fin 4)) ∧
        ¬ IsSemianalyticAt (Cmodel t (Fin 4) (Fin 4)) (curve 2)) ∧
      curve 2 ∈ LocalSet (Fin 4) (Fin 4) 2 2 := by
  have hqqc : Cq (Fin 4) (Fin 4) 2 2 ⊆ Cqc (Fin 4) (Fin 4) := fun p hp =>
    lemma_S4 (Fin 4) (Fin 4) (subset_closure hp)
  refine ⟨fun t => ?_, proposition_S9.1⟩
  have hsub : Cmodel t (Fin 4) (Fin 4) ⊆ Cqc (Fin 4) (Fin 4) := by
    cases t with
    | q => exact hqqc
    | qa => exact lemma_S4 (Fin 4) (Fin 4)
    | qc => exact le_rfl
  have hsup : Cq (Fin 4) (Fin 4) 2 2 ⊆ Cmodel t (Fin 4) (Fin 4) := by
    cases t with
    | q => exact le_rfl
    | qa => exact subset_closure
    | qc => exact hqqc
  refine ⟨theorem_S7 t, ?_, proposition_S9.2 _ hsup hsub⟩
  intro hsa
  obtain ⟨β, hβ1, hβ2, htail⟩ := proposition_S12 _ hsa hsup
  obtain ⟨α, hα1, hα2, hnot⟩ := t1_gap β hβ1 hβ2
  have hmem : α ∈ {α : ℝ | 1 < α ∧ α < 2 ∧ curve α ∈ Cmodel t (Fin 4) (Fin 4)} :=
    ⟨by linarith, hα2, htail α hα1 hα2⟩
  rw [theorem_S7 t] at hmem
  exact hnot hmem
