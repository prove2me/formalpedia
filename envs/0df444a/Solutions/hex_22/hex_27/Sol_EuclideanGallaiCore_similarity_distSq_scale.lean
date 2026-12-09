-- Prove2me | solution 1 for EuclideanGallaiCore.similarity_distSq_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:27:44.896689+00:00
-- url     : https://prove2.me/submissions/d9a9af47-185f-49b1-a7b7-699dc7ec8466

import Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8
import Theorems.hex_b9.hex_91.Thm_EuclideanGallaiCore_sumFin_mul_left

open EuclideanGallaiCore

theorem solution {d : Nat} (lam : Int) (t x y : Fin d → Int) :
    distSq (fun i => lam * x i + t i) (fun i => lam * y i + t i) =
      (lam * lam) * distSq x y := by
  unfold distSq
  rw [← sumFin_mul_left]
  congr 1; funext i
  have hsub : (lam * x i + t i) - (lam * y i + t i) = lam * (x i - y i) := by
    rw [Int.mul_sub]; omega
  rw [hsub]
  calc (lam * (x i - y i)) * (lam * (x i - y i))
      = lam * ((x i - y i) * (lam * (x i - y i))) := Int.mul_assoc _ _ _
    _ = lam * ((lam * (x i - y i)) * (x i - y i)) := by rw [Int.mul_comm (x i - y i) (lam * (x i - y i))]
    _ = lam * (lam * ((x i - y i) * (x i - y i))) := by rw [Int.mul_assoc]
    _ = (lam * lam) * ((x i - y i) * (x i - y i)) := (Int.mul_assoc _ _ _).symm
