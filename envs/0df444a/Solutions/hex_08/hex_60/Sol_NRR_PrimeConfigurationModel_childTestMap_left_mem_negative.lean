-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.childTestMap_left_mem_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:28:41.275622+00:00
-- url     : https://prove2.me/submissions/7cf70607-177d-4e58-9e42-37c5ce23badd

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Theorems.hex_6a.hex_05.Thm_NRR_NiceMV_eval_left_neg


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
variable {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (C : BodySpace K A) (x : M.Point) :
    M.childTestMap hA φ ((C, x), SignedInterval.left) ∈ negativeOrthant p := by
  intro i
  exact φ.eval_left_neg _
end NRR.PrimeConfigurationModel
