-- Prove2me | solution 1 for FourBlockIP.Prop10.feasible_iff_aggregated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:02.833588+00:00
-- url     : https://prove2.me/submissions/70af7837-d7db-451c-b464-6d2e1ca8b159

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data
namespace IDPDilation.AGAux
open FourBlockIP.FPT
def aggVar (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (x : Var I → ℤ) (a : Fin I.r) (l : Fin ℓ) : ℤ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin I.t => I.B i a j = k l), x (.inr (i, j))
theorem global_row_aggregate (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (hk : Function.Injective k)
    (hK : ∀ i a j, ∃ l, I.B i a j = k l) (x : Var I → ℤ) (a : Fin I.r) :
    ∑ i, ∑ j, I.B i a j * x (.inr (i, j)) = ∑ l, k l * aggVar I k x a l := by
  classical
  simp only [aggVar, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hfib : ∀ j : Fin I.t, ∃! l, I.B i a j = k l := by
    intro j
    obtain ⟨l, hl⟩ := hK i a j
    exact ⟨l, hl, fun l' hl' => hk (hl'.symm.trans hl)⟩
  choose L hL using fun j => (hfib j).exists
  have hLu : ∀ j l, I.B i a j = k l ↔ L j = l := by
    intro j l
    constructor
    · intro h; exact hk ((hL j).symm.trans h)
    · intro h; rw [← h]; exact hL j
  rw [← Finset.sum_fiberwise Finset.univ L (fun j => I.B i a j * x (.inr (i, j)))]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr
  · ext j; simp [hLu]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hj]
theorem feasible_iff_aggregated (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (hk : Function.Injective k)
    (hK : ∀ i a j, ∃ l, I.B i a j = k l) (x : Var I → ℤ) :
    Feasible I x ↔
      (∀ a, (∑ j, I.A0 a j * x (.inl j)) + ∑ l, k l * aggVar I k x a l = I.b0 a) ∧
      (∀ i a, (∑ j, I.C i a j * x (.inl j)) + (∑ j, I.D i a j * x (.inr (i, j))) = I.bi i a) ∧
      (∀ j, I.l j ≤ x j ∧ x j ≤ I.u j) := by
  unfold Feasible
  simp only [global_row_aggregate I k hk hK x]
end IDPDilation.AGAux
open FourBlockIP.FPT in
theorem solution (I : Instance) {ℓ : ℕ} (k : Fin ℓ → ℤ) (hk : Function.Injective k)
    (hK : ∀ i a j, ∃ l, I.B i a j = k l) (x : Var I → ℤ) :
    Feasible I x ↔
      (∀ a, (∑ j, I.A0 a j * x (.inl j)) + ∑ l, k l * ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin I.t => I.B i a j = k l), x (.inr (i, j)) = I.b0 a) ∧
      (∀ i a, (∑ j, I.C i a j * x (.inl j)) + (∑ j, I.D i a j * x (.inr (i, j))) = I.bi i a) ∧
      (∀ j, I.l j ≤ x j ∧ x j ≤ I.u j) :=
  IDPDilation.AGAux.feasible_iff_aggregated I k hk hK x
