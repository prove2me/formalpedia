-- Prove2me | solution 1 for MixedPB.mes_style_payment_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:29.487884+00:00
-- url     : https://prove2.me/submissions/b9c07753-ebc0-4db0-b913-5d00ee3b8fb0

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Theorems.hex_19.hex_ae.Thm_MixedPB_exists_least_mes_rate

set_option autoImplicit false

namespace MixedPB.MSExistLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_snoc (I : Instance n P) (s t u : MESStyleState n P) (p : P)
    (h : MESStyleRun I s t) (hstep : MESStyleStep I p t u) : MESStyleRun I s u := by
  induction h with
  | refl s => exact MESStyleRun.step s u u p hstep (MESStyleRun.refl u)
  | step s t' t q h₁ _ ih => exact MESStyleRun.step s t' u q h₁ (ih hstep)

/-- From any state with nonnegative budgets, an unprocessed project can be processed. -/
lemma exists_step (I : Instance n P) (t : MESStyleState n P) (p : P) (hp : p ∉ t.processed)
    (hr : ∀ i, 0 ≤ t.remaining i) :
    ∃ u, MESStyleStep I p t u ∧ (∀ i, 0 ≤ u.remaining i) := by
  by_cases hf : I.cost p ≤ ∑ i ∈ supporters I p, t.remaining i
  · obtain ⟨ρ, hρ⟩ := MixedPB.exists_least_mes_rate I I.cost ⟨t.processed, t.remaining⟩ p hr
      (I.cost_pos p) hf
    refine ⟨⟨insert p t.processed,
      fun i => if i ∈ supporters I p then
        t.remaining i - min (t.remaining i) (ρ * I.cost p) else t.remaining i,
      fun i => if i ∈ supporters I p then
        t.paid i + min (t.remaining i) (ρ * I.cost p) else t.paid i⟩,
      ⟨hp, rfl, Or.inl ⟨hf, ρ, hρ.1, rfl, rfl⟩⟩, fun i => ?_⟩
    simp only
    split_ifs
    · have := min_le_left (t.remaining i) (ρ * I.cost p); linarith
    · exact hr i
  · refine ⟨⟨insert p t.processed,
      fun i => if i ∈ supporters I p then 0 else t.remaining i,
      fun i => if i ∈ supporters I p then t.paid i + t.remaining i else t.paid i⟩,
      ⟨hp, rfl, Or.inr ⟨not_le.1 hf, rfl, rfl⟩⟩, fun i => ?_⟩
    simp only
    split_ifs
    · exact le_rfl
    · exact hr i

end MixedPB.MSExistLemma

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) :
    ∃ π, IsMESStylePayment I B_MES P₀ π := by
  have key : ∀ S : Finset P, ∃ t : MESStyleState n P,
      MESStyleRun I (mesStyleStart B_MES) t ∧ t.processed = S ∧ ∀ i, 0 ≤ t.remaining i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨mesStyleStart B_MES, MESStyleRun.refl _, rfl,
        fun _ => div_nonneg hB (Nat.cast_nonneg n)⟩
    | insert a S ha ih =>
      obtain ⟨t, hrun, hproc, hr⟩ := ih
      obtain ⟨u, hstep, hu⟩ := MixedPB.MSExistLemma.exists_step I t a (hproc ▸ ha) hr
      refine ⟨u, MixedPB.MSExistLemma.run_snoc I _ t u a hrun hstep, ?_, hu⟩
      rw [hstep.2.1, hproc]
  obtain ⟨t, hrun, hproc, -⟩ := key P₀
  exact ⟨t.paid, t, hrun, hproc, rfl⟩
