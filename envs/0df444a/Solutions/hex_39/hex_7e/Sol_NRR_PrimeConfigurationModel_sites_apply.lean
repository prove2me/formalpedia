-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.sites_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:26.743247+00:00
-- url     : https://prove2.me/submissions/be787627-14c5-4fe8-8757-0baf4818588c

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution (M : PrimeConfigurationModel hp) (x : M.Point) :
    M.sites x = M.toConfig x := rfl
end NRR.PrimeConfigurationModel
