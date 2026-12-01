-- Prove2me | solution 1 for PIRLB.guess_hint
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:03.964301+00:00
-- url     : https://prove2.me/submissions/9044be17-aabb-43bb-8750-e795bc2d1ff5

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

open PIRLB

theorem solution {n k t h : ℕ} (T : DualPIR n k t h) :
    ∃ (A₁ : DB n → Fin (2 ^ t)) (A₂ : Batch n k → Fin (2 ^ t) → Fin k → Bool),
      T.success ≤ (2 : ℝ) ^ h * subkeySuccess A₁ A₂ := by
  classical
  set f : T.R × Fin (2 ^ h) → ℝ := fun p =>
    subkeySuccess (T.advice p.1) (fun Q a => T.recon p.1 Q a p.2) with hf
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (T.R × Fin (2 ^ h))) f
    Finset.univ_nonempty
  refine ⟨T.advice p.1, fun Q a => T.recon p.1 Q a p.2, ?_⟩
  -- counting form
  have hR : (0 : ℝ) < Fintype.card T.R := by exact_mod_cast Fintype.card_pos
  have hDQ : (0 : ℝ) ≤ (Fintype.card (DB n × Batch n k) : ℝ) := by positivity
  -- indicator counts
  let E : T.R → Fin (2 ^ h) → DB n × Batch n k → Prop := fun ρ H x =>
    T.recon ρ x.2 (T.advice ρ x.1) H = read x.1 x.2
  have key : ((Finset.univ.filter fun x : T.R × DB n × Batch n k =>
        let a := T.advice x.1 x.2.1
        T.recon x.1 x.2.2 a (T.hint x.1 x.2.1 x.2.2 a) = read x.2.1 x.2.2).card : ℝ) ≤
      ∑ ρ : T.R, ∑ H : Fin (2 ^ h),
        ((Finset.univ.filter fun x : DB n × Batch n k => E ρ H x).card : ℝ) := by
    have h1 : (Finset.univ.filter fun x : T.R × DB n × Batch n k =>
        let a := T.advice x.1 x.2.1
        T.recon x.1 x.2.2 a (T.hint x.1 x.2.1 x.2.2 a) = read x.2.1 x.2.2).card ≤
        ∑ ρ : T.R, ∑ H : Fin (2 ^ h),
          (Finset.univ.filter fun x : DB n × Batch n k => E ρ H x).card := by
      rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro ρ _
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      split_ifs with hx
      · have := Finset.single_le_sum (f := fun H => if E ρ H x then 1 else 0)
          (fun _ _ => by positivity) (Finset.mem_univ (T.hint ρ x.1 x.2 (T.advice ρ x.1)))
        simp only [E] at this
        rw [if_pos hx] at this
        exact this
      · exact Nat.zero_le _
    exact_mod_cast h1
  have hfeq : ∀ ρ H, f (ρ, H) =
      ((Finset.univ.filter fun x : DB n × Batch n k => E ρ H x).card : ℝ) /
        (Fintype.card (DB n × Batch n k) : ℝ) := by
    intro ρ H; simp [hf, subkeySuccess, prob, E]
  have hsucc : T.success = ((Finset.univ.filter fun x : T.R × DB n × Batch n k =>
        let a := T.advice x.1 x.2.1
        T.recon x.1 x.2.2 a (T.hint x.1 x.2.1 x.2.2 a) = read x.2.1 x.2.2).card : ℝ) /
      ((Fintype.card T.R : ℝ) * (Fintype.card (DB n × Batch n k) : ℝ)) := by
    simp [DualPIR.success, prob, Fintype.card_prod]
  rcases hDQ.lt_or_eq with hDQ | hDQ
  · rw [hsucc, div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ ρ : T.R, ∑ H : Fin (2 ^ h),
          ((Finset.univ.filter fun x : DB n × Batch n k => E ρ H x).card : ℝ) := key
      _ = ∑ ρ : T.R, ∑ H : Fin (2 ^ h), f (ρ, H) * (Fintype.card (DB n × Batch n k) : ℝ) := by
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun H _ => ?_
          rw [hfeq, div_mul_cancel₀ _ hDQ.ne']
      _ ≤ ∑ ρ : T.R, ∑ H : Fin (2 ^ h), f p * (Fintype.card (DB n × Batch n k) : ℝ) := by
          gcongr with ρ _ H _
          exact hp _ (Finset.mem_univ _)
      _ = _ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  · have : T.success = 0 := by rw [hsucc, ← hDQ, mul_zero, div_zero]
    rw [this]
    have : 0 ≤ subkeySuccess (T.advice p.1) (fun Q a => T.recon p.1 Q a p.2) := by
      rw [subkeySuccess, prob]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    positivity
