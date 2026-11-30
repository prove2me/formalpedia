-- Prove2me | solution 1 for ConvexRMDP.Supplement.proposition_4_1_item_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:38:42.606551+00:00
-- url     : https://prove2.me/submissions/781914e0-4c8e-49b0-b37a-9ceb01e79192

import Definitions.hex_23.hex_56.Def_ConvexRMDP_RMDP_regOp
import Definitions.hex_e4.hex_8b.Def_ConvexRMDP_Supplement_robustOp
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open ConvexRMDP ConvexRMDP.Supplement

theorem aux_item2 {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : RMDP S A) (b : ℝ) (hb : 0 < b) (v : S → ℝ) (s : S) :
    M.regOp b v s ≤ robustOp M v s ∧
      robustOp M v s ≤ M.regOp b v s + Real.log (Fintype.card A) / b := by
  classical
  set n : ℝ := (Fintype.card A : ℝ) with hn
  have npos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set q : A → ℝ := fun a => M.r s a + M.γ * M.worst v s a with hq
  have hrob : robustOp M v s = Finset.univ.sup' Finset.univ_nonempty q := rfl
  have klnn : ∀ π ∈ stdSimplex ℝ A, 0 ≤ kl π (fun _ => 1 / n) := by
    intro π hπ
    unfold kl
    have step : ∀ a, π a - 1/n ≤ π a * Real.log (π a / (1/n)) := by
      intro a
      rcases eq_or_lt_of_le (hπ.1 a) with h | h
      · rw [← h]; simp only [zero_mul, zero_sub, Left.neg_nonpos_iff]; positivity
      · have hpos : 0 < π a / (1/n) := div_pos h (by positivity)
        have := Real.one_sub_inv_le_log_of_pos hpos
        have h2 := mul_le_mul_of_nonneg_left this h.le
        have e : π a * (1 - (π a / (1/n))⁻¹) = π a - 1/n := by
          field_simp
        rw [e] at h2; exact h2
    have := Finset.sum_le_sum (s := Finset.univ) (fun a _ => step a)
    rw [Finset.sum_sub_distrib, hπ.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn,
      mul_one_div_cancel npos.ne', sub_self] at this
    exact this
  have ub : ∀ x ∈ ((fun π : A → ℝ => ∑ a, π a * q a - kl π (fun _ => 1 / n) / b) '' stdSimplex ℝ A),
      x ≤ robustOp M v s := by
    rintro x ⟨π, hπ, rfl⟩
    have h1 : ∑ a, π a * q a ≤ ∑ a, π a * robustOp M v s :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (by rw [hrob]; exact Finset.le_sup' q (Finset.mem_univ a)) (hπ.1 a))
    rw [← Finset.sum_mul, hπ.2, one_mul] at h1
    have h2 : 0 ≤ kl π (fun _ => 1 / n) / b := div_nonneg (klnn π hπ) hb.le
    show ∑ a, π a * q a - kl π (fun _ => 1 / n) / b ≤ robustOp M v s
    linarith
  have hreg : M.regOp b v s = sSup ((fun π : A → ℝ => ∑ a, π a * q a - kl π (fun _ => 1 / n) / b) '' stdSimplex ℝ A) := rfl
  obtain ⟨a0, _, ha0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have hδ : (Pi.single a0 (1:ℝ) : A → ℝ) ∈ stdSimplex ℝ A := single_mem_stdSimplex ℝ a0
  have val : ∑ a, (Pi.single a0 (1:ℝ) : A → ℝ) a * q a - kl (Pi.single a0 (1:ℝ)) (fun _ => 1 / n) / b
      = q a0 - Real.log n / b := by
    unfold kl
    rw [Finset.sum_eq_single a0, Finset.sum_eq_single a0]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · simp
  constructor
  · rw [hreg]
    exact csSup_le ⟨_, ⟨_, hδ, rfl⟩⟩ ub
  · have hbdd : BddAbove ((fun π : A → ℝ => ∑ a, π a * q a - kl π (fun _ => 1 / n) / b) '' stdSimplex ℝ A) :=
      ⟨_, ub⟩
    have := le_csSup hbdd ⟨_, hδ, rfl⟩
    rw [← hreg] at this
    simp only [] at this
    rw [val] at this
    rw [hrob, ha0]
    linarith
end

namespace ConvexRMDP

namespace Supplement

/-- **Proposition 4.1, item 2** (Grand-Clément & Petrik, arXiv:2209.10187v2, p.11; proof in App. B,
pp.27–28). When `ν_{sa} = 1/|A|` for each `(s,a)` in the regularized operator `T̃`, then for each
`s ∈ S` and `v ∈ ℝ^S`, `T̃` brackets the robust Bellman operator `T` of (3.8):
`T̃(v)_s ≤ T(v)_s ≤ T̃(v)_s + log(|A|)/b`.

**Formalization Note.** `T̃` is the published `RMDP.regOp` (uniform `ν`), `T` is `robustOp`; both use
the same worst-case term `RMDP.worst`. `A` is nonempty and `b > 0` (the regularization scalar). -/
theorem _root_.solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : RMDP S A) (b : ℝ) (hb : 0 < b) (v : S → ℝ) (s : S) :
    M.regOp b v s ≤ robustOp M v s ∧
      robustOp M v s ≤ M.regOp b v s + Real.log (Fintype.card A) / b  := by
  exact aux_item2 M b hb v s


end Supplement

end ConvexRMDP

