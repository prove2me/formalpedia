-- Prove2me | solution 1 for Ning2026AFK.units_zeroSumFree
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T17:57:51.75029+00:00
-- url     : https://prove2.me/submissions/0cb0e9cf-78d3-4565-9ecf-28b52a01e6a8

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs

open Ning2026AFK

theorem solution (k r : ℕ) :
    ZeroSumFree (fun p : Fin r × Fin (k - 1) => (Pi.single p.1 1 : Fin r → ZMod k)) := by
  intro T hT hsum
  obtain ⟨⟨j0, a0⟩, hp⟩ := hT
  -- The count of chosen terms in coordinate `j0`.
  set c := (T.filter fun i => i.1 = j0).card with hc
  have hp_filt : (⟨j0, a0⟩ : Fin r × Fin (k - 1)) ∈ T.filter (fun i => i.1 = j0) :=
    Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hc_pos : 1 ≤ c := Finset.one_le_card.mpr ⟨⟨j0, a0⟩, hp_filt⟩
  -- The count is at most `k - 1`: on the fiber over `j0`, the second coordinate is injective.
  have hc_le : c ≤ k - 1 := by
    have h := Finset.card_le_card_of_injOn (f := fun i : Fin r × Fin (k - 1) => i.2)
      (s := T.filter fun i => i.1 = j0) (t := Finset.univ) (fun i _ => Finset.mem_univ i.2)
      (by
        intro x hx y hy hxy
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
    simpa using h
  by_cases hk : k ≤ 1
  · -- Then `Fin (k - 1)` is empty, contradicting the element `a0`.
    have := a0.isLt
    omega
  · -- For `k ≥ 2`, vanishing of the `j0`-coordinate says `k ∣ c`, but `1 ≤ c ≤ k - 1`.
    have hk2 : 2 ≤ k := by omega
    have hcoord : (c : ZMod k) = 0 := by
      have h1 : (∑ i ∈ T, (Pi.single i.1 1 : Fin r → ZMod k)) j0 = 0 := by
        rw [hsum]
        rfl
      rw [Finset.sum_apply] at h1
      have h2 : (∑ i ∈ T, (Pi.single i.1 (1 : ZMod k) : Fin r → ZMod k) j0)
          = ∑ i ∈ T, (if i.1 = j0 then (1 : ZMod k) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.1 = j0
        · simp [hi]
        · simp [hi]
      rw [h2] at h1
      have h3 : (∑ i ∈ T, (if i.1 = j0 then (1 : ZMod k) else 0)) = (c : ZMod k) := by
        rw [hc, ← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [h3] at h1
      exact h1
    have hdvd : k ∣ c := (ZMod.natCast_eq_zero_iff c k).mp hcoord
    have := Nat.le_of_dvd (by omega : 0 < c) hdvd
    omega
