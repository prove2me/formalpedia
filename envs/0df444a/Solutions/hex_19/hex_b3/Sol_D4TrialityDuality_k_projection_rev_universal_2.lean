-- Prove2me | solution 2 for D4TrialityDuality.k_projection_rev_universal
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:16:12.573397+00:00
-- url     : https://prove2.me/submissions/dc3dc731-91dc-42cb-8422-6e4489b11de1

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

open D4TrialityDuality

private theorem pairBound (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  apply Int.ofNat_le.mp
  change 2 * (a : Int) * b ≤ (a : Int) * a + (b : Int) * b
  have h : ((a : Int) - b)^2 =
      (a : Int) * a + (b : Int) * b - 2 * (a : Int) * b := by grind
  have hs := Int.sq_nonneg ((a : Int) - b)
  omega

private theorem listBound :
    ∀ us : List Nat, sumLin us * sumLin us ≤ us.length * sumSq us := by
  intro us
  induction us with
  | nil => simp [sumLin, sumSq]
  | cons a us ih =>
    have hm : 2 * a * sumLin us ≤ us.length * (a * a) + sumSq us := by
      clear ih
      induction us with
      | nil => simp [sumLin, sumSq]
      | cons b us ih =>
        simp only [sumLin, sumSq, List.length_cons]
        calc
          _ = 2 * a * b + 2 * a * sumLin us := Nat.mul_add _ _ _
          _ ≤ (a * a + b * b) + (us.length * (a * a) + sumSq us) :=
            Nat.add_le_add (pairBound a b) ih
          _ = _ := by grind
    simp only [sumLin, sumSq, List.length_cons]
    calc
      _ = a * a + 2 * a * sumLin us + sumLin us * sumLin us := by grind
      _ ≤ a * a + (us.length * (a * a) + sumSq us) + us.length * sumSq us :=
        Nat.add_le_add (Nat.add_le_add_left hm _) ih
      _ = _ := by grind

theorem solution :
    ∀ rs : List Nat,
      2 * sumPrefixSqRev rs ≤ rs.length * (rs.length + 1) * sumSq rs := by
  intro rs
  induction rs with
  | nil => simp [sumPrefixSqRev, sumSq]
  | cons a rs ih =>
    have hc := listBound (a :: rs)
    simp only [List.length_cons, sumLin] at hc
    have hsq : sumSq rs ≤ sumSq (a :: rs) := by
      simp only [sumSq]
      omega
    rw [sumPrefixSqRev, Nat.mul_add, List.length_cons]
    calc
      _ ≤ 2 * ((rs.length + 1) * sumSq (a :: rs)) +
          rs.length * (rs.length + 1) * sumSq (a :: rs) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hc)
          (Nat.le_trans ih (Nat.mul_le_mul_left _ hsq))
      _ = _ := by grind
