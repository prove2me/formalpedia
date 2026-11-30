-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.continuous_smulBodyPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:40:16.830399+00:00
-- url     : https://prove2.me/submissions/416cdfab-fe87-425c-aac0-a342a77294bf

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Theorems.hex_4a.hex_84.Thm_NRR_Config_continuous_smul
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp) (g : PrimeSymmetry hp) :
    Continuous (M.smulBodyPoint (K := K) (A := A) g) :=
  continuous_fst.prodMk ((M.continuous_smul g).comp continuous_snd)
end NRR.PrimeConfigurationModel
