-- Prove2me | solution 1 for RootFieldNumerics.abel_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:56:55.112933+00:00
-- url     : https://prove2.me/submissions/70d259f1-9a68-46ca-9ac1-940a8dcf6412

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators

private theorem weighted_prefix_bound (n : ℕ) :
    ∀ (f u : Fin (n + 1) → ℝ),
      (∀ a b, a ≤ b → f b ≤ f a) →
      (∀ i, 0 ≤ ∑ k ∈ Finset.Iic i, u k) →
      f (Fin.last n) * (∑ i, u i) ≤ ∑ i, f i * u i := by
  induction n with
  | zero =>
    intro f u hf hu
    simp
  | succ n ih =>
    intro f u hf hu
    have hp : ∀ i : Fin (n + 1), 0 ≤ ∑ k ∈ Finset.Iic i, u k.castSucc := by
      intro i
      simpa only [Fin.sum_Iic_castSucc] using hu i.castSucc
    have hi := ih (fun i => f i.castSucc) (fun i => u i.castSucc)
      (fun a b hab => hf a.castSucc b.castSucc hab) hp
    have hs : 0 ≤ ∑ i : Fin (n + 1), u i.castSucc := by
      simpa only [← Fin.top_eq_last n, Finset.Iic_top] using hp (Fin.last n)
    have hmono : f (Fin.last (n + 1)) ≤ f (Fin.last n).castSucc :=
      hf _ _ (Fin.le_last _)
    have hm := mul_le_mul_of_nonneg_right hmono hs
    rw [Fin.sum_univ_castSucc (fun i => u i),
        Fin.sum_univ_castSucc (fun i => f i * u i)]
    nlinarith

theorem solution {N : ℕ} (f u : Fin N → ℝ)
    (hf : ∀ a b, a ≤ b → f b ≤ f a)
    (hu : ∀ i, 0 ≤ ∑ k ∈ Finset.Iic i, u k)
    (h0 : ∀ i : Fin N, (i : ℕ) + 1 = N → ∑ k ∈ Finset.Iic i, u k = 0) :
    0 ≤ ∑ k, f k * u k := by
  cases N with
  | zero => simp
  | succ n =>
    have htotal : (∑ i : Fin (n + 1), u i) = 0 := by
      simpa only [← Fin.top_eq_last n, Finset.Iic_top] using h0 (Fin.last n) rfl
    have h := weighted_prefix_bound n f u hf hu
    simpa only [htotal, mul_zero] using h
