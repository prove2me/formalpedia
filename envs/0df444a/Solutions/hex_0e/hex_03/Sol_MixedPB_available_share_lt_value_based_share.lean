-- Prove2me | solution 1 for MixedPB.available_share_lt_value_based_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:59:13.052091+00:00
-- url     : https://prove2.me/submissions/f7144405-5771-4f49-9458-9686bc52659f

import Theorems.hex_4f.hex_e5.Thm_MixedPB_rebalanced_endowment_eq_min
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (hP₀ : P₀.Nonempty) (vstar : ℝ) (α : ℝ) (hα : 0 < α) (b : Fin n → ℝ)
    (hb : IsRebalanced I α (valueBasedPayment I μ P₀ vstar) b) (αV : ℝ)
    (hαV : IsMinimumVoterBudgetShare I (valueBasedPayment I μ P₀ vstar) b αV) :
    α < αV := by
  set π := valueBasedPayment I μ P₀ vstar with hπdef
  have hval : ∀ p, 0 < projectValue I μ p := fun p => by
    unfold projectValue
    have : (0 : ℝ) < (supporters I p).card := by
      exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
    have := hμ p; have := I.cost_pos p; positivity
  have hterm : ∀ p, 0 < μ p / max (projectValue I μ p) vstar := fun p =>
    div_pos (hμ p) (lt_max_of_lt_left (hval p))
  have hπ0 : ∀ i, 0 ≤ π i := fun i =>
    Finset.sum_nonneg fun p _ => (hterm p).le
  obtain ⟨p, hp⟩ := hP₀
  obtain ⟨i0, hi0⟩ := I.support_nonempty p
  have hi0' : p ∈ I.approvals i0 := (Finset.mem_filter.1 hi0).2
  have hπpos : 0 < π i0 :=
    Finset.sum_pos (fun q _ => hterm q) ⟨p, Finset.mem_inter.2 ⟨hp, hi0'⟩⟩
  obtain ⟨L, hL, rfl⟩ := hαV
  obtain ⟨⟨hb0, hsum⟩, -⟩ := id hb
  have hBpos := I.budget_pos
  -- every budget is at most L, and the budget of i0 is strictly below L
  have hle : ∀ i, b i ≤ L := by
    intro i
    rcases (hb0 i).lt_or_eq with hpos | hz
    · have := rebalanced_endowment_eq_min I α π b L hb hL i hpos
      linarith [hπ0 i]
    · rw [← hz]
      -- some voter has positive budget, so L > 0
      have hsumpos : 0 < ∑ j, b j := by rw [hsum]; positivity
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ)) (g := b) (by simpa using hsumpos)
      have := rebalanced_endowment_eq_min I α π b L hb hL j hj
      linarith [hπ0 j]
  have hlt : b i0 < L := by
    rcases (hb0 i0).lt_or_eq with hpos | hz
    · have := rebalanced_endowment_eq_min I α π b L hb hL i0 hpos
      linarith
    · rw [← hz]
      have := hL.1 i0
      have hsumpos : 0 < ∑ j, b j := by rw [hsum]; positivity
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ)) (g := b) (by simpa using hsumpos)
      have := rebalanced_endowment_eq_min I α π b L hb hL j hj
      linarith [hπ0 j]
  have hsumlt : ∑ i, b i < ∑ _i : Fin n, L :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ _, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumlt
  rw [hsum] at hsumlt
  rw [lt_div_iff₀ hBpos]
  linarith
