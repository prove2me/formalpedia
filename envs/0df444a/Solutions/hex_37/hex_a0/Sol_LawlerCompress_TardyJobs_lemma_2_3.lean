-- Prove2me | solution 1 for LawlerCompress.TardyJobs.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:03:04.412702+00:00
-- url     : https://prove2.me/submissions/1e61d8fd-cc12-40cf-9f4b-db30cdc74331

import Definitions.hex_6c.hex_dc.Def_LawlerCompress_TardyJobs_Canonical

set_option autoImplicit false

namespace Sol_LC_lemma_2_3
open LawlerCompress.TardyJobs

variable {m : ℕ} (I : Instance m)

lemma higher_trans {a b c : Fin I.n} (h1 : higher I a b) (h2 : higher I b c) : higher I a c := by
  simp only [higher, Fin.lt_def] at *
  omega

lemma higher_irrefl (a : Fin I.n) : ¬ higher I a a := by
  simp only [higher, Fin.lt_def]
  omega

lemma higher_total {a b : Fin I.n} (h : a ≠ b) : higher I a b ∨ higher I b a := by
  have : a.val ≠ b.val := fun e => h (Fin.ext e)
  simp only [higher, Fin.lt_def]
  omega

lemma rank_lt {E : Finset (Fin I.n)} {j k : Fin I.n} (hj : j ∈ E) (hjk : higher I j k) :
    (E.filter (fun h => higher I h j)).card < (E.filter (fun h => higher I h k)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, Finset.mem_filter.2 ⟨hj, hjk⟩, fun h => higher_irrefl I j (Finset.mem_filter.1 h).2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, higher_trans I hx.2 hjk⟩

lemma card_tbar_le (p t : ℕ) : (tbar I p t).card ≤ kappa I p := by
  classical
  set E := eligible I p t
  let r : Fin I.n → ℕ := fun j => (E.filter (fun h => higher I h j)).card
  have hmap : ∀ j ∈ tbar I p t, r j ∈ Finset.range (kappa I p) := by
    intro j hj
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  have hinj : Set.InjOn r (tbar I p t) := by
    intro j hj k hk hr
    by_contra hne
    have hjE : j ∈ E := (Finset.mem_filter.1 hj).1
    have hkE : k ∈ E := (Finset.mem_filter.1 hk).1
    rcases higher_total I hne with h | h
    · exact absurd hr (rank_lt I hjE h).ne
    · exact absurd hr (rank_lt I hkE h).ne'
  have := Finset.card_le_card_of_injOn r hmap hinj
  simpa using this

lemma mem_tbar_p {p t : ℕ} {j : Fin I.n} (h : j ∈ tbar I p t) : I.p j = p := by
  unfold tbar eligible at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1.1

lemma p_mem (j : Fin I.n) : I.p j ∈ Finset.Icc 1 (dmax I) := by
  refine Finset.mem_Icc.2 ⟨I.p_pos j, (I.p_le_d j).trans ?_⟩
  exact Finset.le_sup (f := I.d) (Finset.mem_univ j)

lemma part1 :
    (∑ j, (cbar I j).card) =
      ∑ p ∈ Finset.Icc 1 (dmax I), ∑ t ∈ Finset.Icc p (dmax I), (tbar I p t).card := by
  classical
  have hL : ∀ j, (cbar I j).card =
      ∑ p ∈ Finset.Icc 1 (dmax I), ∑ t ∈ Finset.Icc p (dmax I),
        (if j ∈ tbar I p t then 1 else 0) := by
    intro j
    rw [Finset.sum_eq_single_of_mem (I.p j) (p_mem I j)]
    · unfold cbar
      rw [Finset.card_filter]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg]
      intro h
      exact hb (mem_tbar_p I h).symm
  have hR : ∀ p t, (tbar I p t).card = ∑ j, (if j ∈ tbar I p t then 1 else 0) := by
    intro p t
    rw [Finset.sum_boole]
    simp
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

lemma dmax_pos (hn : 1 ≤ I.n) : 1 ≤ dmax I := by
  have := p_mem I ⟨0, hn⟩
  exact (Finset.mem_Icc.1 this).1.trans (Finset.mem_Icc.1 this).2

lemma part2 (hn : 1 ≤ I.n) :
    ((∑ p ∈ Finset.Icc 1 (dmax I), ∑ t ∈ Finset.Icc p (dmax I), (tbar I p t).card : ℕ) : ℝ) ≤
      (m : ℝ) * dmax I ^ 2 * (1 + Real.log (dmax I)) := by
  set D := dmax I with hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast dmax_pos I hn
  have step : ∀ p ∈ Finset.Icc 1 D,
      ((∑ t ∈ Finset.Icc p D, (tbar I p t).card : ℕ) : ℝ) ≤ (m : ℝ) * D ^ 2 * (p : ℝ)⁻¹ := by
    intro p hp
    obtain ⟨hp1, hpD⟩ := Finset.mem_Icc.1 hp
    have h1 : (∑ t ∈ Finset.Icc p D, (tbar I p t).card) ≤ (D + 1 - p) * (m * (D / p)) := by
      calc (∑ t ∈ Finset.Icc p D, (tbar I p t).card)
          ≤ ∑ t ∈ Finset.Icc p D, kappa I p := Finset.sum_le_sum fun t _ => card_tbar_le I p t
        _ = (D + 1 - p) * (m * (D / p)) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, kappa]
    have h2 : ((D + 1 - p : ℕ) : ℝ) ≤ D := by
      have : D + 1 - p ≤ D := by omega
      exact_mod_cast this
    have h3 : ((D / p : ℕ) : ℝ) ≤ (D : ℝ) / p := Nat.cast_div_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
    calc ((∑ t ∈ Finset.Icc p D, (tbar I p t).card : ℕ) : ℝ)
        ≤ (((D + 1 - p) * (m * (D / p)) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((D + 1 - p : ℕ) : ℝ) * ((m : ℝ) * ((D / p : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ (D : ℝ) * ((m : ℝ) * ((D : ℝ) / p)) := by
          apply mul_le_mul h2 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (m : ℝ) * D ^ 2 * (p : ℝ)⁻¹ := by field_simp
  calc ((∑ p ∈ Finset.Icc 1 D, ∑ t ∈ Finset.Icc p D, (tbar I p t).card : ℕ) : ℝ)
      = ∑ p ∈ Finset.Icc 1 D, ((∑ t ∈ Finset.Icc p D, (tbar I p t).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ p ∈ Finset.Icc 1 D, (m : ℝ) * D ^ 2 * (p : ℝ)⁻¹ := Finset.sum_le_sum step
    _ = (m : ℝ) * D ^ 2 * ((harmonic D : ℚ) : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ (m : ℝ) * D ^ 2 * (1 + Real.log D) := by
        apply mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) (by positivity)

end Sol_LC_lemma_2_3

open LawlerCompress.TardyJobs in
theorem solution :
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℝ, 0 < K ∧
    ∀ I : Instance m, 1 ≤ I.n → EDD I →
      (∑ j, (cbar I j).card) =
        (∑ p ∈ Finset.Icc 1 (dmax I), ∑ t ∈ Finset.Icc p (dmax I), (tbar I p t).card) ∧
      ((∑ j, (cbar I j).card) : ℝ) ≤
        (m : ℝ) * dmax I ^ 2 * (1 + Real.log (dmax I)) ∧
      (m : ℝ) * dmax I ^ 2 * (1 + Real.log (dmax I)) ≤
        K * dmax I ^ 2 * (1 + Real.log (dmax I)) := by
  intro m hm
  refine ⟨m, by exact_mod_cast hm, fun I hn _ => ⟨Sol_LC_lemma_2_3.part1 I, ?_, le_rfl⟩⟩
  have h := Sol_LC_lemma_2_3.part2 I hn
  rw [← Sol_LC_lemma_2_3.part1 I] at h
  exact_mod_cast h
