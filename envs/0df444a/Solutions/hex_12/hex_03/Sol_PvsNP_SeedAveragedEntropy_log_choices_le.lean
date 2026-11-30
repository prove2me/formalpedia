-- Prove2me | solution 1 for PvsNP.SeedAveragedEntropy.log_choices_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T16:49:06.083903+00:00
-- url     : https://prove2.me/submissions/dadf2c7e-3865-4c87-b900-9e60f1359584

import Mathlib

set_option autoImplicit false

namespace SeedAveragedEntropyProof

/-- If each exceptional word passes only an epsilon fraction of seeds,
the total accepted-word count averaged over seeds is at most the
unrestricted good-word count plus epsilon times the universe size. -/
theorem total_hit_mass {Seed Word : Type} [Fintype Seed] [Fintype Word] [DecidableEq Word]
    (good : Finset Word) (hit : Seed → Word → Bool) (ε : ℝ) (nonneg : 0 ≤ ε)
    (error : ∀ w, w ∉ good →
      (∑ z : Seed, if hit z w then (1 : ℝ) else 0) ≤ ε * Fintype.card Seed) :
    (∑ z : Seed, ∑ w : Word, if hit z w then (1 : ℝ) else 0) ≤
      (Fintype.card Seed : ℝ) * (good.card + ε * Fintype.card Word) := by
  classical
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ w : Word, ((if w ∈ good then (Fintype.card Seed : ℝ) else 0) +
        ε * Fintype.card Seed) := by
      apply Finset.sum_le_sum
      intro w _
      by_cases present : w ∈ good
      · rw [if_pos present]
        have bounded :
            (∑ z : Seed, if hit z w then (1 : ℝ) else 0) ≤ Fintype.card Seed := by
          calc
            _ ≤ ∑ _z : Seed, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro z _
              split <;> norm_num
            _ = _ := by simp
        exact bounded.trans (le_add_of_nonneg_right (by positivity))
      · simpa only [if_neg present, zero_add] using error w present
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring

/-- Donor choices are padded by one on anchors that do not pass a seed's
test. If each seed's remaining total choices encode into its accepted
words, the averaged logarithmic donor charge is controlled by the count of
genuine words and the two-sided false-positive contribution. -/
theorem log_choices_le {Seed Anchor Word : Type} [Fintype Seed] [Fintype Anchor]
    [Nonempty Anchor] [Fintype Word] [DecidableEq Word]
    (good : Finset Word) (hit : Seed → Word → Bool) (choices : Seed → Anchor → ℕ)
    (ε : ℝ) (nonneg : 0 ≤ ε)
    (positive : ∀ z a, 0 < choices z a)
    (encode : ∀ z, (∑ a : Anchor, (choices z a : ℝ)) ≤
      Fintype.card Anchor + ∑ w : Word, if hit z w then (1 : ℝ) else 0)
    (error : ∀ w, w ∉ good →
      (∑ z : Seed, if hit z w then (1 : ℝ) else 0) ≤ ε * Fintype.card Seed) :
    (∑ z : Seed, ∑ a : Anchor, Real.log (choices z a : ℝ)) ≤
      (Fintype.card Seed : ℝ) * Fintype.card Anchor *
        Real.log ((Fintype.card Anchor + (good.card : ℝ) + ε * Fintype.card Word) /
          Fintype.card Anchor) := by
  let aCount : ℝ := Fintype.card Anchor
  let total : ℝ := aCount + (good.card : ℝ) + ε * Fintype.card Word
  let factor := total / aCount
  have aPos : 0 < aCount := by
    dsimp [aCount]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Anchor)
  have totalPos : 0 < total := by dsimp [total]; positivity
  have factorPos : 0 < factor := div_pos totalPos aPos
  have count :
      (∑ z : Seed, ∑ a : Anchor, (choices z a : ℝ)) ≤ Fintype.card Seed * total := by
    calc
      _ ≤ ∑ z : Seed, (aCount + ∑ w : Word, if hit z w then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun z _ => encode z
      _ = (Fintype.card Seed : ℝ) * aCount +
           ∑ z : Seed, ∑ w : Word, if hit z w then (1 : ℝ) else 0 := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ _ := by
        calc
          _ ≤ (Fintype.card Seed : ℝ) * aCount +
              Fintype.card Seed * (good.card + ε * Fintype.card Word) :=
            add_le_add le_rfl (total_hit_mass good hit ε nonneg error)
          _ = _ := by dsimp [total]; ring
  have normCount :
      (∑ z : Seed, ∑ a : Anchor, (choices z a : ℝ) / factor) ≤
        (Fintype.card Seed : ℝ) * aCount := by
    simp_rw [← Finset.sum_div]
    apply (div_le_iff₀ factorPos).mpr
    calc
      _ ≤ (Fintype.card Seed : ℝ) * total := count
      _ = _ := by dsimp [factor]; field_simp [aPos.ne']
  have each (z : Seed) (a : Anchor) :
      Real.log (choices z a : ℝ) - Real.log factor ≤ (choices z a : ℝ) / factor - 1 := by
    have pos : 0 < (choices z a : ℝ) := by exact_mod_cast positive z a
    rw [← Real.log_div pos.ne' factorPos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos pos factorPos)
  have sum_each := Finset.sum_le_sum (s := (Finset.univ : Finset Seed))
    (fun z _ => Finset.sum_le_sum (s := (Finset.univ : Finset Anchor)) (fun a _ => each z a))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum_each
  change
    (∑ z : Seed, ∑ a : Anchor, Real.log (choices z a : ℝ)) -
      (Fintype.card Seed : ℝ) * (aCount * Real.log factor) ≤
      (∑ z : Seed, ∑ a : Anchor, (choices z a : ℝ) / factor) -
        (Fintype.card Seed : ℝ) * (aCount * 1) at sum_each
  simpa only [mul_assoc, factor, total, aCount] using (show
      (∑ z : Seed, ∑ a : Anchor, Real.log (choices z a : ℝ)) ≤
        (Fintype.card Seed : ℝ) * (aCount * Real.log factor) by linarith)

end SeedAveragedEntropyProof


theorem solution {Seed Anchor Word : Type} [Fintype Seed] [Fintype Anchor]
    [Nonempty Anchor] [Fintype Word] [DecidableEq Word]
    (good : Finset Word) (hit : Seed → Word → Bool) (choices : Seed → Anchor → ℕ)
    (ε : ℝ) (nonneg : 0 ≤ ε)
    (positive : ∀ z a, 0 < choices z a)
    (encode : ∀ z, (∑ a : Anchor, (choices z a : ℝ)) ≤
      Fintype.card Anchor + ∑ w : Word, if hit z w then (1 : ℝ) else 0)
    (error : ∀ w, w ∉ good →
      (∑ z : Seed, if hit z w then (1 : ℝ) else 0) ≤ ε * Fintype.card Seed) :
    (∑ z : Seed, ∑ a : Anchor, Real.log (choices z a : ℝ)) ≤
      (Fintype.card Seed : ℝ) * Fintype.card Anchor *
        Real.log ((Fintype.card Anchor + (good.card : ℝ) + ε * Fintype.card Word) /
          Fintype.card Anchor) :=
  SeedAveragedEntropyProof.log_choices_le good hit choices ε nonneg positive encode error
