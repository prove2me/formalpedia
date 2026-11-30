-- Prove2me | solution 1 for FourBlockIP.Prop9.radius_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:17:04.947347+00:00
-- url     : https://prove2.me/submissions/8a161ff6-dc67-4f53-be7b-8c2555863275

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

namespace FourBlockIP.Prop9Aux
open FourBlockIP.FPT

theorem le_domainLength {ι : Type*} [Fintype ι] (l u : ι → ℤ) (j : ι) :
    |u j - l j| ≤ (domainLength l u : ℤ) := by
  have h : (u j - l j).natAbs ≤ domainLength l u :=
    Finset.le_sup (f := fun j => (u j - l j).natAbs) (Finset.mem_univ j)
  rw [Int.abs_eq_natAbs]; exact_mod_cast h

theorem domainLength_le_of {ι : Type*} [Fintype ι] (l u : ι → ℤ) (B : ℤ)
    (h : ∀ j, |u j - l j| ≤ B) : (domainLength l u : ℤ) ≤ max B 0 := by
  have : domainLength l u ≤ (max B 0).toNat := by
    apply Finset.sup_le
    intro j _
    have := h j
    rw [Int.abs_eq_natAbs] at this
    omega
  have h2 : (((max B 0).toNat : ℕ) : ℤ) = max B 0 := Int.toNat_of_nonneg (le_max_right _ _)
  calc (domainLength l u : ℤ) ≤ (((max B 0).toNat : ℕ) : ℤ) := by exact_mod_cast this
    _ = max B 0 := h2

theorem radius_bound (I : Instance) :
    max (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℤ)
        (domainLength (fun j : Fin I.t => ∑ i, I.l (.inr (i, j)))
          (fun j => ∑ i, I.u (.inr (i, j))) : ℤ) ≤
      ((1 + I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) := by
  set D : ℤ := (domainLength I.l I.u : ℤ)
  have hD : 0 ≤ D := by positivity
  have hND : (0 : ℤ) ≤ (I.n : ℤ) * D := by positivity
  apply max_le
  · have := domainLength_le_of (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) D
      (fun j => le_domainLength I.l I.u (.inl j))
    push_cast
    calc _ ≤ max D 0 := this
      _ = D := max_eq_left hD
      _ ≤ _ := by nlinarith
  · have := domainLength_le_of (fun j : Fin I.t => ∑ i, I.l (.inr (i, j)))
      (fun j => ∑ i, I.u (.inr (i, j))) ((I.n : ℤ) * D) (fun j => by
        rw [← Finset.sum_sub_distrib]
        calc |∑ i, (I.u (.inr (i, j)) - I.l (.inr (i, j)))|
            ≤ ∑ i, |I.u (.inr (i, j)) - I.l (.inr (i, j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin I.n, D := Finset.sum_le_sum fun i _ => le_domainLength I.l I.u _
          _ = (I.n : ℤ) * D := by simp)
    push_cast
    calc _ ≤ max ((I.n : ℤ) * D) 0 := this
      _ = (I.n : ℤ) * D := max_eq_left hND
      _ ≤ _ := by nlinarith

end FourBlockIP.Prop9Aux

open FourBlockIP.FPT in
theorem solution (I : Instance) :
    max (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℤ)
        (domainLength (fun j : Fin I.t => ∑ i, I.l (.inr (i, j)))
          (fun j => ∑ i, I.u (.inr (i, j))) : ℤ) ≤
      ((1 + I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) :=
  FourBlockIP.Prop9Aux.radius_bound I
