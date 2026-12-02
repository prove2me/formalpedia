-- Prove2me | solution 1 for SymNormLoad.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:12.885618+00:00
-- url     : https://prove2.me/submissions/67aa936c-6140-4dd3-ad3d-73427029f1c6

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform
import Definitions.hex_42.hex_30.Def_SymNormLoad_loadVec
import Definitions.hex_cb.hex_e1.Def_SymNormLoad_Phi__cbe170
import Definitions.hex_8a.hex_8b.Def_SymNormLoad_greedyLoad
import Theorems.hex_e6.hex_9c.Thm_SymNormLoad_lemma_2_6
import Theorems.hex_f1.hex_51.Thm_SymNormLoad_corollary_2_8

section
namespace SymNormLoad.Dev.Lem29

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


theorem loadVec_nonneg {N M : ℕ} (p : Fin N → Fin M → ℝ) (hp : ∀ j i, 0 ≤ p j i)
    (σ : Fin N → Fin M) : 0 ≤ loadVec p σ := by
  intro i
  exact Finset.sum_nonneg (fun j _ => hp _ _)

theorem greedyLoad_nonneg {N M : ℕ} (hM : 2 ≤ M) (h : ℝ → ℝ) (p : Fin N → Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ p j i) : 0 ≤ greedyLoad h p :=
  prefix_nonneg hM h p hp N

end SymNormLoad.Dev.Lem29

namespace SymNormLoad

theorem chk_lemma_2_9 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (N : ℕ) (p : Fin N → Fin M → ℝ) (hp : ∀ j i, 0 ≤ p j i)
    (hopt : ∃ σ : Fin N → Fin M, Ψ (loadVec p σ) ≤ 1) :
    Phi h (greedyLoad h p) ≤ (M : ℝ) * (1 + (harmonic M : ℝ)) := by
  obtain ⟨σ, hσ⟩ := hopt
  have h1 := SymNormLoad.lemma_2_6 M hM Ψ hΨ h hh N p hp σ
  have h2 := SymNormLoad.corollary_2_8 M hM Ψ hΨ h hh (greedyLoad h p) (loadVec p σ)
    (Dev.Lem29.greedyLoad_nonneg hM h p hp) (Dev.Lem29.loadVec_nonneg p hp σ) hσ
  nlinarith

end SymNormLoad
end

theorem solution : type_of% @SymNormLoad.chk_lemma_2_9 := @SymNormLoad.chk_lemma_2_9
