-- Prove2me | solution 2 for NRR.PrimeConfigurationModel.sites_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.145564+00:00
-- url     : https://prove2.me/submissions/988b3be7-2b55-4b80-9c0f-a225a3068ff9

import Mathlib
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
theorem solution (M : PrimeConfigurationModel hp) (x : M.Point) :
    M.sites x = M.toConfig x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold M.sites; try unfold M.toConfig; first | rfl | simp_all | ring | omega | grind | aesop)
