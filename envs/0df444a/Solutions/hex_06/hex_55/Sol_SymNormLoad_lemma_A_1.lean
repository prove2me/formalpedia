-- Prove2me | solution 1 for SymNormLoad.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:12.844988+00:00
-- url     : https://prove2.me/submissions/79e3cab1-7000-41bd-ab04-9a5cd2c24419

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform
import Definitions.hex_42.hex_30.Def_SymNormLoad_loadVec
import Definitions.hex_cb.hex_e1.Def_SymNormLoad_Phi__cbe170
import Definitions.hex_8a.hex_8b.Def_SymNormLoad_greedyLoad
import Theorems.hex_31.hex_3b.Thm_SymNormLoad_lemma_2_9
import Theorems.hex_05.hex_c1.Thm_SymNormLoad_lemma_2_10

section
namespace SymNormLoad.Dev.LemA1

open Function

theorem step_props {M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (L q : Fin M → ℝ) :
    ∃ i0 : Fin M, greedyStep h L q = update L i0 (L i0 + q i0) ∧
      ∀ i, greedyCost h L q i0 ≤ greedyCost h L q i := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (greedyCost h L q) Finset.univ_nonempty
  have hS : (greedyArgmin h L q).Nonempty := by
    refine ⟨m, ?_⟩
    simp only [greedyArgmin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i'
    exact hm i' (Finset.mem_univ _)
  refine ⟨(greedyArgmin h L q).min' hS, ?_, ?_⟩
  · unfold greedyStep
    rw [dif_pos hS]
  · intro i
    have := Finset.min'_mem (greedyArgmin h L q) hS
    simp only [greedyArgmin, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this i

theorem step_ge {M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (L q : Fin M → ℝ) (hq : 0 ≤ q) :
    L ≤ greedyStep h L q := by
  obtain ⟨i0, he, -⟩ := step_props hM h L q
  rw [he]
  intro k
  by_cases hk : k = i0
  · subst hk
    simp
    exact hq k
  · rw [update_of_ne hk]

theorem prefix_nonneg {N M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (p : Fin N → Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ p j i) (n : ℕ) : 0 ≤ greedyLoadPrefix h p n := by
  induction n with
  | zero => simp [greedyLoadPrefix]
  | succ n ih =>
    simp only [greedyLoadPrefix]
    split_ifs with hn
    · exact ih.trans (step_ge hM h _ _ (fun i => hp _ i))
    · exact ih


theorem greedyLoad_nonneg {N M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (p : Fin N → Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ p j i) : 0 ≤ greedyLoad h p :=
  prefix_nonneg hM h p hp N

end SymNormLoad.Dev.LemA1

namespace SymNormLoad

theorem chk_lemma_A_1 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (N : ℕ) (p : Fin N → Fin M → ℝ) (hp : ∀ j i, 0 ≤ p j i)
    (hopt : ∃ σ : Fin N → Fin M, Ψ (loadVec p σ) ≤ 1) :
    Phi h (greedyLoad h p) ≤ (M : ℝ) * (1 + (harmonic M : ℝ)) ∧
      Ψ (greedyLoad h p) ≤ (Real.log M + (harmonic M : ℝ)) / Real.log (3 / 2) := by
  have h9 := SymNormLoad.lemma_2_9 M hM Ψ hΨ h hh N p hp hopt
  refine ⟨h9, ?_⟩
  have h10 := SymNormLoad.lemma_2_10 M hM Ψ hΨ h hh (greedyLoad h p)
    (Dev.LemA1.greedyLoad_nonneg hM h p hp)
  have hc : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h3 : (Phi h (greedyLoad h p) - M) / M ≤ (harmonic M : ℝ) := by
    rw [div_le_iff₀ hMpos]
    nlinarith
  calc Ψ (greedyLoad h p) ≤ (1 / Real.log (3 / 2)) *
        (Real.log M + (Phi h (greedyLoad h p) - M) / M) := h10
    _ ≤ (1 / Real.log (3 / 2)) * (Real.log M + (harmonic M : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = _ := by field_simp

end SymNormLoad
end

theorem solution : type_of% @SymNormLoad.chk_lemma_A_1 := @SymNormLoad.chk_lemma_A_1
