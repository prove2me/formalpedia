-- Prove2me | solution 1 for DownwardClosedDelegationCore.bernstein_partition_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:00:14.497561+00:00
-- url     : https://prove2.me/submissions/85dcffc3-5c49-4bf6-a8e4-5c0e63fabcda

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q
import Theorems.hex_84.hex_64.Thm_DownwardClosedDelegationCore_binom_gt_zero
import Theorems.hex_dd.hex_87.Thm_DownwardClosedDelegationCore_binom_succ
import Theorems.hex_49.hex_fa.Thm_DownwardClosedDelegationCore_ipow_succ
import Theorems.hex_60.hex_f7.Thm_DownwardClosedDelegationCore_sumTo_add
import Theorems.hex_4a.hex_7a.Thm_DownwardClosedDelegationCore_sumTo_mul_left
import Theorems.hex_8b.hex_85.Thm_DownwardClosedDelegationCore_sumTo_succ

open DownwardClosedDelegationCore

theorem solution (d : Nat) (x y : Int) :
    sumTo d (fun k => bernsteinTerm d k x y) = ipow (x + y) d := by
  induction d with
  | zero =>
    unfold sumTo bernsteinTerm binom ipow
    simp
  | succ d ih =>
    have hsplit : ∀ k : Nat, k ≤ d →
        bernsteinTerm (d + 1) (k + 1) x y =
          x * bernsteinTerm d k x y + y * bernsteinTerm d (k + 1) x y := by
      intro k hk
      unfold bernsteinTerm
      have hsub : d + 1 - (k + 1) = d - k := by omega
      rw [hsub, binom_succ]
      have hcast : ((binom d k + binom d (k + 1) : Nat) : Int) =
          (binom d k : Int) + (binom d (k + 1) : Int) := by omega
      rw [hcast, Int.add_mul]
      have hx_term : (binom d k : Int) * (ipow x (k + 1) * ipow y (d - k)) =
          x * ((binom d k : Int) * (ipow x k * ipow y (d - k))) := by
        rw [ipow_succ]
        calc (binom d k : Int) * (x * ipow x k * ipow y (d - k))
            = (binom d k : Int) * (x * (ipow x k * ipow y (d - k))) := by rw [Int.mul_assoc x]
          _ = ((binom d k : Int) * x) * (ipow x k * ipow y (d - k)) := (Int.mul_assoc _ _ _).symm
          _ = (x * (binom d k : Int)) * (ipow x k * ipow y (d - k)) := by rw [Int.mul_comm (binom d k : Int) x]
          _ = x * ((binom d k : Int) * (ipow x k * ipow y (d - k))) := Int.mul_assoc _ _ _
      have hy_term : (binom d (k + 1) : Int) * (ipow x (k + 1) * ipow y (d - k)) =
          y * ((binom d (k + 1) : Int) * (ipow x (k + 1) * ipow y (d - (k + 1)))) := by
        by_cases hkd : k = d
        · subst hkd
          rw [binom_gt_zero k (k + 1) (by omega)]
          simp
        · have hdk : d - k = (d - (k + 1)) + 1 := by omega
          rw [hdk, ipow_succ]
          calc (binom d (k + 1) : Int) * (ipow x (k + 1) * (y * ipow y (d - (k + 1))))
              = (binom d (k + 1) : Int) * ((ipow x (k + 1) * y) * ipow y (d - (k + 1))) := by rw [Int.mul_assoc (ipow x (k + 1))]
            _ = (binom d (k + 1) : Int) * ((y * ipow x (k + 1)) * ipow y (d - (k + 1))) := by rw [Int.mul_comm (ipow x (k + 1)) y]
            _ = (binom d (k + 1) : Int) * (y * (ipow x (k + 1) * ipow y (d - (k + 1)))) := by rw [Int.mul_assoc y]
            _ = ((binom d (k + 1) : Int) * y) * (ipow x (k + 1) * ipow y (d - (k + 1))) := (Int.mul_assoc _ _ _).symm
            _ = (y * (binom d (k + 1) : Int)) * (ipow x (k + 1) * ipow y (d - (k + 1))) := by rw [Int.mul_comm _ y]
            _ = y * ((binom d (k + 1) : Int) * (ipow x (k + 1) * ipow y (d - (k + 1)))) := Int.mul_assoc _ _ _
      rw [hx_term, hy_term]
    have hshift : ∀ m : Nat, (f : Nat → Int) →
        sumTo (m + 1) f = f 0 + sumTo m (fun k => f (k + 1)) := by
      intro m f
      induction m with
      | zero => unfold sumTo; rfl
      | succ m ihm =>
        rw [sumTo_succ (m + 1) f, ihm, sumTo_succ m (fun k => f (k + 1))]
        omega
    have hcong : ∀ m : Nat, (f g : Nat → Int) → (∀ k, k ≤ m → f k = g k) → sumTo m f = sumTo m g := by
      intro m f g hfg
      induction m with
      | zero => unfold sumTo; exact hfg 0 (Nat.le_refl 0)
      | succ m ihm =>
        rw [sumTo_succ, sumTo_succ, ihm (fun k hk => hfg k (Nat.le_trans hk (Nat.le_succ m))), hfg (m + 1) (Nat.le_refl (m + 1))]
    rw [hshift d (fun k => bernsteinTerm (d + 1) k x y)]
    rw [hcong d (fun k => bernsteinTerm (d + 1) (k + 1) x y)
        (fun k => x * bernsteinTerm d k x y + y * bernsteinTerm d (k + 1) x y) hsplit]
    rw [sumTo_add, sumTo_mul_left, sumTo_mul_left]
    have h0 : bernsteinTerm (d + 1) 0 x y = y * bernsteinTerm d 0 x y := by
      unfold bernsteinTerm
      have hb1 : binom (d + 1) 0 = 1 := rfl
      have hb2 : binom d 0 = 1 := by cases d <;> rfl
      have hx0 : ipow x 0 = 1 := rfl
      have hs1 : d + 1 - 0 = d + 1 := by omega
      have hs2 : d - 0 = d := by omega
      rw [hb1, hb2, hx0, hs1, hs2, ipow_succ]
      simp
    have htail : bernsteinTerm d (d + 1) x y = 0 := by
      unfold bernsteinTerm
      rw [binom_gt_zero d (d + 1) (by omega)]
      simp
    have hy_sum : bernsteinTerm (d + 1) 0 x y + y * sumTo d (fun k => bernsteinTerm d (k + 1) x y) =
        y * sumTo d (fun k => bernsteinTerm d k x y) := by
      rw [h0, ← Int.mul_add]
      congr 1
      have hlast : sumTo (d + 1) (fun k => bernsteinTerm d k x y) =
          sumTo d (fun k => bernsteinTerm d k x y) := by
        rw [sumTo_succ, htail]; omega
      rw [← hlast, hshift d (fun k => bernsteinTerm d k x y)]
    have hstep : bernsteinTerm (d + 1) 0 x y +
        (x * sumTo d (fun k => bernsteinTerm d k x y) +
         y * sumTo d (fun k => bernsteinTerm d (k + 1) x y)) =
        x * sumTo d (fun k => bernsteinTerm d k x y) +
        (bernsteinTerm (d + 1) 0 x y + y * sumTo d (fun k => bernsteinTerm d (k + 1) x y)) := by omega
    rw [hstep, hy_sum, ← Int.add_mul, ih]
    rfl
