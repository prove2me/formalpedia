-- Prove2me | Definitions.hex_12.hex_2c.Def_row23_rh_supp_RH67156Slab16Cell07
-- name    : row23_rh_supp_RH67156Slab16Cell07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:15:59.234524+00:00
-- url     : https://prove2.me/theorems/122ce0e7-435d-4249-b390-b423415881dd
-- title:
--   Row 23 RH support: RH67156Slab16Cell07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_21.hex_93.Def_row23_rh_supp_RH67156Slab16Fast07Prefixes
import Definitions.hex_ad.hex_8e.Def_row23_rh_supp_RH67156Slab16Pilot07R016Rest
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156TopSlab16R016
theorem cell07_checked : Arb4.cellOK slab 7 = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 (slab.cell 7).tn slab.tq) (slab.cell 7).oc
      (slab.N - 2) (StO.init (ArbEcon.OrderK.cfg64 (slab.cell 7).tn slab.tq) 5) =
      RH67156Slab16Pilot07.state39 := by
    change runO RH67156Slab16Fast07.cfg RH67156Slab16Fast07.oc 19499 RH67156Slab16Fast07.state00 = RH67156Slab16Fast07.state39
    exact RH67156Slab16Fast07.prefix11
  have h2 : runO (ArbEcon.OrderK.cfg64 (slab.cell 7).tn slab.tq) (slab.cell 7).oc 1
      RH67156Slab16Pilot07.state39 = RH67156Slab16Pilot07.state40 := by
    change runO RH67156Slab16Fast07.cfg RH67156Slab16Fast07.oc 1 RH67156Slab16Fast07.state39 = RH67156Slab16Fast07.state40
    exact RH67156Slab16Fast07.transition12
  unfold Arb4.cellOK
  dsimp only
  rw [h1, h2]
  exact pilot07_rest
end RH67156TopSlab16R016
#print axioms RH67156TopSlab16R016.cell07_checked


