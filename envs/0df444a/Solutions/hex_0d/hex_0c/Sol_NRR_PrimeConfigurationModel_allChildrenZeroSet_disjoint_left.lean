-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.allChildrenZeroSet_disjoint_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:41:25.973734+00:00
-- url     : https://prove2.me/submissions/1ccb2c16-f2a5-45f9-808b-6aee362271b6

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Theorems.hex_5d.hex_8e.Thm_NRR_zero_not_mem_negativeOrthant
import Theorems.hex_08.hex_60.Thm_NRR_PrimeConfigurationModel_childTestMap_left_mem_negative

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
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Disjoint (M.allChildrenZeroSet hA φ) (M.leftBoundary K A) := by
  rw [Set.disjoint_left]
  rintro ⟨⟨C, x⟩, t⟩ hz hleft
  change t = SignedInterval.left at hleft
  subst t
  have hzero : M.childTestMap hA φ ((C, x), SignedInterval.left) = 0 := hz
  have hneg := M.childTestMap_left_mem_negative hA φ C x
  exact zero_not_mem_negativeOrthant hp (hzero ▸ hneg)
end NRR.PrimeConfigurationModel
