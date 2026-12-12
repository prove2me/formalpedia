-- Prove2me | solution 2 for SandpileSharpHessianExt.discLapD_cylindrical_eq_discLap2D
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:15:20.677965+00:00
-- url     : https://prove2.me/submissions/2edef07f-4e8f-4529-a040-d413828636f0

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_93.hex_25.Thm_SandpileSharpHessianExt_discLapD_eq_sum_second_diffs
import Theorems.hex_cb.hex_f0.Thm_SandpileSharpHessianExt_sumFin_two_nonzero

open SandpileSharpHessianExt

theorem solution
    {d : Nat} (i j : Fin d) (hij : i ≠ j)
    (f : Int × Int → Int) (x : Fin d → Int) :
    discLapD (cylLift i j f) x = discLap2D f (x i, x j) := by
  rw [discLapD_eq_sum_second_diffs]
  have hsum := sumFin_two_nonzero
    (fun k => cylLift i j f (addBasis x k 1) + cylLift i j f (addBasis x k (-1)) - 2 * cylLift i j f x)
    i j hij (by
      intro k hki hkj
      have hne_i : i ≠ k := fun h => hki h.symm
      have hne_j : j ≠ k := fun h => hkj h.symm
      unfold cylLift addBasis
      simp [hne_i, hne_j]
      omega)
  rw [hsum]
  have hji : j ≠ i := fun h => hij h.symm
  unfold cylLift addBasis discLap2D
  simp only [ite_true, hij, hji, ite_false]
  have hsi : x i + -1 = x i - 1 := by omega
  have hsj : x j + -1 = x j - 1 := by omega
  rw [hsi, hsj]
  omega
