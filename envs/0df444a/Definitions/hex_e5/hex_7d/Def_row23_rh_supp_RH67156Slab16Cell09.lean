-- Prove2me | Definitions.hex_e5.hex_7d.Def_row23_rh_supp_RH67156Slab16Cell09
-- name    : row23_rh_supp_RH67156Slab16Cell09
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:17:10.173187+00:00
-- url     : https://prove2.me/theorems/e57dc26f-92bf-43b7-aa4e-d97d5f1c3dc5
-- title:
--   Row 23 RH support: RH67156Slab16Cell09
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_39.hex_96.Def_row23_rh_supp_RH67156Slab16Fast09Prefixes
import Definitions.hex_11.hex_ee.Def_row23_rh_supp_RH67156Slab16Pilot09R016Rest
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156TopSlab16R016
theorem cell09_checked : Arb4.cellOK slab 9 = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 (slab.cell 9).tn slab.tq) (slab.cell 9).oc
      (slab.N - 2) (StO.init (ArbEcon.OrderK.cfg64 (slab.cell 9).tn slab.tq) 5) =
      RH67156Slab16Pilot09.state39 := by
    change runO RH67156Slab16Fast09.cfg RH67156Slab16Fast09.oc 19499 RH67156Slab16Fast09.state00 = RH67156Slab16Fast09.state39
    exact RH67156Slab16Fast09.prefix11
  have h2 : runO (ArbEcon.OrderK.cfg64 (slab.cell 9).tn slab.tq) (slab.cell 9).oc 1
      RH67156Slab16Pilot09.state39 = RH67156Slab16Pilot09.state40 := by
    change runO RH67156Slab16Fast09.cfg RH67156Slab16Fast09.oc 1 RH67156Slab16Fast09.state39 = RH67156Slab16Fast09.state40
    exact RH67156Slab16Fast09.transition12
  unfold Arb4.cellOK
  dsimp only
  rw [h1, h2]
  exact pilot09_rest
end RH67156TopSlab16R016
#print axioms RH67156TopSlab16R016.cell09_checked


