-- Prove2me | solution 1 for QBehNSA.corollary_S8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:48:19.69762+00:00
-- url     : https://prove2.me/submissions/5b89aada-38ad-4e81-8fd8-efa4c46600f4

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic
import Theorems.hex_99.hex_d9.Thm_QBehNSA_proposition_S12
import Theorems.hex_04.hex_23.Thm_QBehNSA_lemma_S6
import Theorems.hex_0e.hex_62.Thm_QBehNSA_proposition_S2
import Theorems.hex_95.hex_55.Thm_QBehNSA_lemma_S4

open QBehNSA
/-- Points of the curve inside `C_qc` with `1 < α < 2` are of the form `2 − 2/m`
(Lemma S6 and Proposition S2). -/
private lemma s8_class (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hq : curve α ∈ Cqc (Fin 4) (Fin 4)) :
    ∃ m : ℕ, 3 ≤ m ∧ α = 2 - 2 / (m : ℝ) := by
  have hsync : Synchronous (curve α) := fun i => by simp [curve]
  have hF : Ffun (curve α) α = 0 := by
    simp [Ffun, curve, Fin.sum_univ_four]
    ring
  obtain ⟨K, i1, i2, i3, hnt, P, hP, hsum⟩ := lemma_S6 (curve α) hq hsync α hF
  exact proposition_S2 P hP α h1 h2 hsum

/-- Every interval `(β, 2)` with `β ≥ 1` contains a point not of the form `2 − 2/m`. -/
private lemma s8_gap (β : ℝ) (hβ1 : 1 < β) (hβ2 : β < 2) :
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

private lemma s8_key (C : Set (Behavior (Fin 4) (Fin 4) 2 2))
    (hq : Cq (Fin 4) (Fin 4) 2 2 ⊆ C) (hc : C ⊆ Cqc (Fin 4) (Fin 4)) : ¬ IsSemialgebraic C := by
  intro hsa
  obtain ⟨β, hβ1, hβ2, htail⟩ := proposition_S12 C hsa hq
  obtain ⟨α, hα1, hα2, hnot⟩ := s8_gap β hβ1 hβ2
  exact hnot (s8_class α (by linarith) hα2 (hc (htail α hα1 hα2)))

/-- **Corollary S8.** arXiv:2609.18865v1, Corollary S8, p. 10. Every set `C ⊆ ℝ⁶⁴` with
`C_q ⊆ C ⊆ C_qc` is nonsemialgebraic (arbitrary real coefficients). In particular this holds for
`C_q`, `C_qa` and `C_qc`. -/
theorem solution :
    (∀ C : Set (Behavior (Fin 4) (Fin 4) 2 2),
        Cq (Fin 4) (Fin 4) 2 2 ⊆ C → C ⊆ Cqc (Fin 4) (Fin 4) → ¬ IsSemialgebraic C) ∧
      ¬ IsSemialgebraic (Cq (Fin 4) (Fin 4) 2 2) ∧
      ¬ IsSemialgebraic (Cqa (Fin 4) (Fin 4) 2 2) ∧
      ¬ IsSemialgebraic (Cqc (Fin 4) (Fin 4)) := by
  have hqqc : Cq (Fin 4) (Fin 4) 2 2 ⊆ Cqc (Fin 4) (Fin 4) := fun p hp =>
    lemma_S4 (Fin 4) (Fin 4) (subset_closure hp)
  exact ⟨s8_key, s8_key _ le_rfl hqqc, s8_key _ subset_closure (lemma_S4 (Fin 4) (Fin 4)),
    s8_key _ hqqc le_rfl⟩
