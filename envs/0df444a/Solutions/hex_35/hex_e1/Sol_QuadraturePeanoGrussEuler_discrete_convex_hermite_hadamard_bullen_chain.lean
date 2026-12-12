-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.discrete_convex_hermite_hadamard_bullen_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:25:55.482673+00:00
-- url     : https://prove2.me/submissions/683dfa05-2421-4837-9d34-db6b38e10ca2

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_b3.hex_24.Thm_QuadraturePeanoGrussEuler_disc_convex_secant
import Theorems.hex_c4.hex_58.Thm_QuadraturePeanoGrussEuler_disc_trap_upper_alg
import Theorems.hex_42.hex_83.Thm_QuadraturePeanoGrussEuler_pos_mul_le_cancel
import Theorems.hex_d4.hex_6b.Thm_QuadraturePeanoGrussEuler_sum1_congr
import Theorems.hex_89.hex_7c.Thm_QuadraturePeanoGrussEuler_sum1_linear_id
import Theorems.hex_37.hex_bb.Thm_QuadraturePeanoGrussEuler_sum1_pred
import Theorems.hex_d6.hex_cb.Thm_QuadraturePeanoGrussEuler_sum1_rev
import Theorems.hex_f6.hex_71.Thm_QuadraturePeanoGrussEuler_sum1_split

open QuadraturePeanoGrussEuler

theorem solution (f : Nat → Int) (n : Nat) (hn : 1 ≤ n)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) :
    4 * (n : Int) * f n ≤ discTrap f n ∧
    discTrap f n ≤ (n : Int) * (f 0 + 2 * f n + f (2 * n)) ∧
    (n : Int) * (f 0 + 2 * f n + f (2 * n)) ≤ 2 * (n : Int) * (f 0 + f (2 * n)) := by
  have hmid0 : 2 * f n ≤ f 0 + f (2 * n) := by
    have hsec := disc_convex_secant f hconv 0 n (2 * n) (by omega) (by omega)
    have hpos : 0 < (n : Int) := by omega
    apply pos_mul_le_cancel (n : Int) _ _ hpos
    grind
  -- Split sum1 f (2*n) into sum1 f (n - 1) + f n + sum1 (fun j => f (n + j)) (n - 1) + f (2*n)
  have h2n : 2 * n = n + n := by omega
  have hsp1 : sum1 f (2 * n) = sum1 f n + sum1 (fun j => f (n + j)) n := by
    rw [h2n]; exact sum1_split f n n
  have hfn : sum1 f n = sum1 f (n - 1) + f n := sum1_pred f n hn
  have hf2n : sum1 (fun j => f (n + j)) n = sum1 (fun j => f (n + j)) (n - 1) + f (2 * n) := by
    have h := sum1_pred (fun j => f (n + j)) n hn
    have hidx : n + n = 2 * n := by omega
    rw [hidx] at h
    exact h
  have htrap_eq : discTrap f n
      = f 0 + 2 * sum1 f (n - 1) + 2 * f n + 2 * sum1 (fun j => f (n + j)) (n - 1) + f (2 * n) := by
    simp only [discTrap]
    rw [hsp1, hfn, hf2n]
    omega
  -- Part 1: Lower bound 4*n*f n ≤ discTrap f n
  have hrev : sum1 (fun j => f (n - j)) (n - 1) = sum1 f (n - 1) := by
    have hr := sum1_rev f n (n - 1) (by omega)
    rw [hr]
    exact sum1_congr (n - 1) (fun j hj1 _ => by
      have hidx : n - (n - 1) + j - 1 = j := by omega
      rw [hidx])
  have hpair_ge : ∀ m : Nat, m ≤ n - 1 →
      2 * (m : Int) * f n ≤ sum1 (fun j => f (n - j)) m + sum1 (fun j => f (n + j)) m := by
    intro m hm
    induction m with
    | zero => simp [sum1]
    | succ r ih =>
      rw [sum1, sum1]
      have hih := ih (by omega)
      have hsec := disc_convex_secant f hconv (n - (r + 1)) n (n + (r + 1)) (by omega) (by omega)
      have hpair : 2 * f n ≤ f (n - (r + 1)) + f (n + (r + 1)) := by
        apply pos_mul_le_cancel ((r : Int) + 1) _ _ (by omega)
        have hc1 : (((n + (r + 1) : Nat) : Int)) - (((n - (r + 1) : Nat) : Int)) = 2 * ((r : Int) + 1) := by omega
        have hc2 : (((n + (r + 1) : Nat) : Int)) - (n : Int) = (r : Int) + 1 := by omega
        have hc3 : (n : Int) - (((n - (r + 1) : Nat) : Int)) = (r : Int) + 1 := by omega
        rw [hc1, hc2, hc3] at hsec
        grind
      have hcast : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
      rw [hcast]; grind
  have hlow_sum := hpair_ge (n - 1) (Nat.le_refl (n - 1))
  rw [hrev] at hlow_sum
  have hlow : 4 * (n : Int) * f n ≤ discTrap f n := by
    rw [htrap_eq]
    have hcm : (((n - 1 : Nat) : Int)) = (n : Int) - 1 := by omega
    rw [hcm] at hlow_sum
    grind
  -- Part 2: Upper bound discTrap f n ≤ n*(f 0 + 2*f n + f (2*n))
  have hsec_sum : ∀ m : Nat, m ≤ n - 1 →
      (n : Int) * (sum1 f m + sum1 (fun j => f (n + j)) m)
        ≤ ((n : Int) * (m : Int) - sum1 (fun j => (j : Int)) m) * f 0
          + (n : Int) * (m : Int) * f n
          + sum1 (fun j => (j : Int)) m * f (2 * n) := by
    intro m hm
    induction m with
    | zero => simp [sum1]
    | succ r ih =>
      rw [sum1, sum1, sum1]
      have hih := ih (by omega)
      have hsL := disc_convex_secant f hconv 0 (r + 1) n (by omega) (by omega)
      have hsR := disc_convex_secant f hconv n (n + (r + 1)) (2 * n) (by omega) (by omega)
      have hcast : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
      have hcast2 : (((2 * n : Nat) : Int)) = 2 * (n : Int) := by omega
      have hcast3 : (((n + (r + 1) : Nat) : Int)) = (n : Int) + (r : Int) + 1 := by omega
      rw [hcast] at hsL
      rw [hcast2, hcast3] at hsR
      rw [hcast]
      grind
  have hup_sum := hsec_sum (n - 1) (Nat.le_refl (n - 1))
  have hlin := sum1_linear_id (n - 1)
  have hup : discTrap f n ≤ (n : Int) * (f 0 + 2 * f n + f (2 * n)) := by
    apply pos_mul_le_cancel (n : Int) _ _ (by omega)
    rw [htrap_eq]
    have hcm : (((n - 1 : Nat) : Int)) = (n : Int) - 1 := by omega
    rw [hcm] at hup_sum hlin
    exact disc_trap_upper_alg (n : Int) (sum1 (fun j => (j : Int)) (n - 1))
      (f 0) (f n) (f (2 * n)) (sum1 f (n - 1)) (sum1 (fun j => f (n + j)) (n - 1)) hlin hup_sum
  -- Part 3: Bullen ≤ Trapezoid
  have hbul_trap : (n : Int) * (f 0 + 2 * f n + f (2 * n)) ≤ 2 * (n : Int) * (f 0 + f (2 * n)) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hmid0 (by omega : 0 ≤ (n : Int))
    grind
  exact ⟨hlow, hup, hbul_trap⟩
