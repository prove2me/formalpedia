-- Prove2me | Definitions.hex_7a.hex_73.Def_row23_rh_supp_RH66388Slab16Cell12
-- name    : row23_rh_supp_RH66388Slab16Cell12
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:50:19.360512+00:00
-- url     : https://prove2.me/theorems/7a73856b-073e-45c8-83b3-3e7918300bc0
-- title:
--   Row 23 RH support: RH66388Slab16Cell12
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_79.hex_e6.Def_row23_rh_supp_RH66388Slab16Fast12Prefixes
import Definitions.hex_65.hex_8c.Def_row23_rh_supp_RH66388Slab16Pilot12R016Rest
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388TopSlab16R016
theorem cell12_checked : Arb4.cellOK slab 12 = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 (slab.cell 12).tn slab.tq) (slab.cell 12).oc
      (slab.N - 2) (StO.init (ArbEcon.OrderK.cfg64 (slab.cell 12).tn slab.tq) 5) =
      RH66388Slab16Pilot12.state39 := by
    change runO RH66388Slab16Fast12.cfg RH66388Slab16Fast12.oc 19499 RH66388Slab16Fast12.state00 = RH66388Slab16Fast12.state39
    exact RH66388Slab16Fast12.prefix11
  have h2 : runO (ArbEcon.OrderK.cfg64 (slab.cell 12).tn slab.tq) (slab.cell 12).oc 1
      RH66388Slab16Pilot12.state39 = RH66388Slab16Pilot12.state40 := by
    change runO RH66388Slab16Fast12.cfg RH66388Slab16Fast12.oc 1 RH66388Slab16Fast12.state39 = RH66388Slab16Fast12.state40
    exact RH66388Slab16Fast12.transition12
  unfold Arb4.cellOK
  dsimp only
  rw [h1, h2]
  exact pilot12_rest
end RH66388TopSlab16R016
#print axioms RH66388TopSlab16R016.cell12_checked


