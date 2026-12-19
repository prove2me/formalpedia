-- Prove2me | solution 1 for ProperEqExtensive.Sec5.km_symbolic_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:26:19.028693+00:00
-- url     : https://prove2.me/submissions/cf96ac4a-b49d-4922-9ce9-9b1d880132ea

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_3f.hex_90.Thm_ProperEqExtensive_Sec5_km_local_max_proper

namespace ProperEqExtensive.KSP

open ProperEqExtensive Classical Polynomial

/-- Two real polynomials are eventually comparable on `(0, ε₁)`. -/
lemma eventually_cmp (p q : ℝ[X]) : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ((∀ ε, 0 < ε → ε < ε₁ → p.eval ε ≤ q.eval ε) ∨ (∀ ε, 0 < ε → ε < ε₁ → q.eval ε ≤ p.eval ε)) := by
  set d := q - p with hd
  by_cases hd0 : d = 0
  · refine ⟨1, one_pos, Or.inl fun ε _ _ => ?_⟩
    have : q.eval ε - p.eval ε = 0 := by rw [← eval_sub, ← hd, hd0, eval_zero]
    linarith
  set T : Finset ℝ := insert 1 (d.roots.toFinset.filter (fun x => 0 < x)) with hT
  have hTne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set ε₁ := T.min' hTne with hε₁
  have hpos : 0 < ε₁ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · exact (Finset.mem_filter.1 hy).2
  have hnoroot : ∀ c, 0 < c → c < ε₁ → d.eval c ≠ 0 := by
    intro c hc0 hc1 hroot
    have hmem : c ∈ T := Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Multiset.mem_toFinset.2 ((mem_roots hd0).2 hroot), hc0⟩)
    exact absurd (Finset.min'_le T c hmem) (not_le.2 hc1)
  refine ⟨ε₁, hpos, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨a, ha0, ha1, hab⟩, ⟨b, hb0, hb1, hba⟩⟩ := hcon
  -- d a < 0 < d b
  have hda : d.eval a < 0 := by rw [hd, eval_sub]; linarith
  have hdb : 0 < d.eval b := by rw [hd, eval_sub]; linarith
  have hcont : ContinuousOn (fun x => d.eval x) (Set.uIcc a b) := d.continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Set.uIcc (d.eval a) (d.eval b) := Set.mem_uIcc.2 (Or.inl ⟨hda.le, hdb.le⟩)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont h0
  rcases Set.mem_uIcc.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact hnoroot c (by linarith) (by linarith) hc0

/-- A finite family of polynomials has an eventual maximum near `0⁺`. -/
lemma eventually_max {β : Type} (P : β → ℝ[X]) (A : Finset β) (hA : A.Nonempty) :
    ∃ b ∈ A, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a ∈ A, ∀ ε, 0 < ε → ε < ε₀ → (P a).eval ε ≤ (P b).eval ε := by
  induction A using Finset.induction_on with
  | empty => exact absurd hA (by simp)
  | insert x A hx ih =>
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · subst hAe
      refine ⟨x, Finset.mem_insert_self _ _, 1, one_pos, fun a ha ε _ _ => ?_⟩
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · exact le_rfl
      · simp at ha
    obtain ⟨b, hb, ε₀, hε₀, hmax⟩ := ih hAne
    obtain ⟨ε₁, hε₁, hcmp⟩ := eventually_cmp (P x) (P b)
    rcases hcmp with hle | hge
    · refine ⟨b, Finset.mem_insert_of_mem hb, min ε₀ ε₁, lt_min hε₀ hε₁, fun a ha ε h0 h1 => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hle ε h0 (lt_of_lt_of_le h1 (min_le_right _ _))
      · exact hmax a ha ε h0 (lt_of_lt_of_le h1 (min_le_left _ _))
    · refine ⟨x, Finset.mem_insert_self _ _, min ε₀ ε₁, lt_min hε₀ hε₁, fun a ha ε h0 h1 => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact le_rfl
      · exact (hmax a ha ε h0 (lt_of_lt_of_le h1 (min_le_left _ _))).trans
          (hge ε h0 (lt_of_lt_of_le h1 (min_le_right _ _)))

theorem main {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    ∃ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      G.IsEpsProperEq ε (fun j (a : S j) => ε ^ (r j a : ℕ) / ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) := by
  -- the expected potential, up to the common positive factor `∏ Z_j`, is a polynomial in `ε`
  let Pr : (∀ i, S i ≃ Fin (Fintype.card (S i))) → ℝ[X] := fun r =>
    ∑ s : (∀ j, S j), C (Φ s) * X ^ (∑ j, (r j (s j) : ℕ))
  let Zp : ℝ → ℝ := fun ε => ∏ j, ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)
  have hZ : ∀ ε, 0 < ε → 0 < Zp ε := by
    intro ε hε
    apply Finset.prod_pos
    intro j _
    have hm : 0 < Fintype.card (S j) := Fintype.card_pos
    exact Finset.sum_pos (fun k _ => pow_pos hε _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hval : ∀ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) ε,
      ∑ s, (∏ j, (fun j (a : S j) => ε ^ (r j a : ℕ) /
          ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) j (s j)) * Φ s = (Pr r).eval ε / Zp ε := by
    intro r ε
    simp only [Pr, Zp, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  haveI : Nonempty (∀ i, S i ≃ Fin (Fintype.card (S i))) := ⟨fun i => Fintype.equivFin (S i)⟩
  obtain ⟨r, -, ε₀, hε₀, hmax⟩ := eventually_max Pr Finset.univ Finset.univ_nonempty
  refine ⟨r, min ε₀ 1, lt_min hε₀ one_pos, fun ε h0 h1 => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hεe : ε < ε₀ := lt_of_lt_of_le h1 (min_le_left _ _)
  apply (ProperEqExtensive.Sec5.km_local_max_proper G Φ hpot ε h0 hε1).1 r
  intro i r'
  rw [hval, hval]
  exact div_le_div_of_nonneg_right (hmax _ (Finset.mem_univ _) ε h0 hεe) (hZ ε h0).le

end ProperEqExtensive.KSP

open ProperEqExtensive Classical in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    ∃ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      G.IsEpsProperEq ε (fun j (a : S j) => ε ^ (r j a : ℕ) / ∑ k : Fin (Fintype.card (S j)), ε ^ (k : ℕ)) :=
  ProperEqExtensive.KSP.main G Φ hpot
