-- Prove2me | solution 1 for ProperEqExtensive.L55.ustar_system_typo
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:03:32.584202+00:00
-- url     : https://prove2.me/submissions/f2195566-3977-4429-a2af-ce3799a6a630

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.L55

open ProperEqExtensive

/-- Root `0` with one decision point whose actions are the sequences `1` and `2`. -/
abbrev tT : TFDP where
  m := 3
  k := 1
  root := 0
  parent := ![0]
  dec := ![none, some 0, some 0]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1]
  depth_lt := by decide

lemma acts_tT : tT.acts 0 = {1, 2} := by decide

lemma ustar_tT : tT.ustar ![0, 1, 0] 1 = 1 := by
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨![1, 1, 0], ⟨⟨by simp, fun j => ?_, fun σ => ?_⟩, by simp⟩, ?_⟩, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [acts_tT]; simp [Finset.sum_pair]
  · fin_cases σ <;> simp
  · simp [ip, Fin.sum_univ_succ]
  · rintro _ ⟨x, ⟨⟨h0, hj, hnn⟩, h1⟩, rfl⟩
    have e := hj 0
    rw [acts_tT] at e
    simp [Finset.sum_pair] at e
    have h2 : x 2 = 0 := by
      have := hnn 2
      have h0' : x 0 = 1 := h0
      linarith
    show ip ![0, 1, 0] x ≤ 1
    simp [ip, Fin.sum_univ_succ, h1]

theorem ustar_system_typo' :
    ∃ (T : TFDP) (u : Fin T.m → ℝ), ∀ (Ws : Fin T.m → Fin T.m → ℝ) (Wd : Fin T.m → Fin T.k → ℝ),
      (∀ σ σ', Ws σ σ' = ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j) →
      (∀ σ j, ∃ a ∈ T.acts j, Wd σ j = Ws σ a) →
      ∃ σ, Ws σ T.root ≠ T.ustar u σ := by
  refine ⟨tT, ![0, 1, 0], fun Ws Wd h1 h2 => ⟨1, ?_⟩⟩
  have hleaf : ∀ σ (τ : Fin 3), τ ≠ 0 → Ws σ τ = 0 := by
    intro σ τ hτ
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact absurd hj.symm (by simpa using hτ)
  obtain ⟨a, ha, hWa⟩ := h2 1 0
  have ha0 : a ≠ 0 := by
    rw [acts_tT] at ha
    fin_cases a <;> simp_all
  have hroot : Ws 1 0 = Wd 1 0 := by
    rw [h1]
    have : Finset.univ.filter (fun j : Fin 1 => tT.parent j = 0) = {0} := by decide
    rw [this, Finset.sum_singleton]
  show Ws 1 0 ≠ tT.ustar ![0, 1, 0] 1
  rw [ustar_tT, hroot, hWa, hleaf 1 a ha0]
  norm_num

end ProperEqExtensive.L55

open ProperEqExtensive in
theorem solution :
    ∃ (T : TFDP) (u : Fin T.m → ℝ), ∀ (Ws : Fin T.m → Fin T.m → ℝ) (Wd : Fin T.m → Fin T.k → ℝ),
      (∀ σ σ', Ws σ σ' = ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j) →
      (∀ σ j, ∃ a ∈ T.acts j, Wd σ j = Ws σ a) →
      ∃ σ, Ws σ T.root ≠ T.ustar u σ :=
  ProperEqExtensive.L55.ustar_system_typo'
