-- Prove2me | solution 2 for SandpileSharpHessianExt.discLapD_axial_barrier_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:17:27.841304+00:00
-- url     : https://prove2.me/submissions/06df92f9-e9e5-4ab7-8415-9353b1c39b53

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_93.hex_25.Thm_SandpileSharpHessianExt_discLapD_eq_sum_second_diffs
import Theorems.hex_99.hex_33.Thm_SandpileSharpHessianExt_sumFin_single_nonzero
import Theorems.hex_bc.hex_70.Thm_SandpileSharpHessianExt_two_mul_triInt

open SandpileSharpHessianExt

theorem solution
    {d : Nat} (i0 : Fin d) (h R : Int) (x : Fin d → Int) :
    let c_h : Int := 2 * (d : Int) - 1 - h
    let V : (Fin d → Int) → Int := fun y => c_h * triInt (y i0 - R)
    discLapD V x = c_h := by
  intro c_h V
  rw [discLapD_eq_sum_second_diffs]
  have hsum := sumFin_single_nonzero
    (fun k => V (addBasis x k 1) + V (addBasis x k (-1)) - 2 * V x)
    i0 (by
      intro k hk
      have hne : i0 ≠ k := fun heq => hk heq.symm
      dsimp only [V, addBasis]
      simp [hne]
      omega)
  rw [hsum]
  dsimp only [V, addBasis]
  simp only [ite_true]
  let m : Int := x i0 - R
  have hm1 : x i0 + 1 - R = m + 1 := by omega
  have hm2 : x i0 + (-1) - R = m - 1 := by omega
  rw [hm1, hm2]
  have h2p := two_mul_triInt (m + 1)
  have h2m := two_mul_triInt (m - 1)
  have h20 := two_mul_triInt m
  have hdiff : triInt (m + 1) + triInt (m - 1) - 2 * triInt m = 1 := by
    have he1 : (m + 1) * (m + 1 - 1) = m * m + m := by
      have : m + 1 - 1 = m := by omega
      rw [this, Int.add_mul, Int.one_mul]
    have he2 : (m - 1) * (m - 1 - 1) = m * m - 3 * m + 2 := by
      have : m - 1 - 1 = m - 2 := by omega
      rw [this, Int.sub_mul, Int.mul_sub, Int.one_mul]
      have h2m' : m * 2 = 2 * m := Int.mul_comm m 2
      omega
    have he3 : m * (m - 1) = m * m - m := by
      rw [Int.mul_sub, Int.mul_one]
    omega
  have hfact : c_h * triInt (m + 1) + c_h * triInt (m - 1) - 2 * (c_h * triInt m) =
      c_h * (triInt (m + 1) + triInt (m - 1) - 2 * triInt m) := by
    rw [Int.mul_sub, Int.mul_add]
    have : c_h * (2 * triInt m) = 2 * (c_h * triInt m) := by
      rw [← Int.mul_assoc, Int.mul_comm c_h 2, Int.mul_assoc]
    omega
  rw [hfact, hdiff, Int.mul_one]
