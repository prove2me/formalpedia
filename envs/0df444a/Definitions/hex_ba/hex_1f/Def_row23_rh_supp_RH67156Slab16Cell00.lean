-- Prove2me | Definitions.hex_ba.hex_1f.Def_row23_rh_supp_RH67156Slab16Cell00
-- name    : row23_rh_supp_RH67156Slab16Cell00
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:54:31.282802+00:00
-- url     : https://prove2.me/theorems/ba1f9968-6c80-4fae-8c7e-e4697dacce27
-- title:
--   Row 23 RH support: RH67156Slab16Cell00
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_46.hex_61.Def_row23_rh_supp_RH67156Slab16Fast00Prefixes
import Definitions.hex_d8.hex_c4.Def_row23_rh_supp_RH67156Slab16Pilot00R016Rest
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156TopSlab16R016
theorem cell00_checked : Arb4.cellOK slab 0 = true := by
  have h1 : runO (ArbEcon.OrderK.cfg64 (slab.cell 0).tn slab.tq) (slab.cell 0).oc
      (slab.N - 2) (StO.init (ArbEcon.OrderK.cfg64 (slab.cell 0).tn slab.tq) 5) =
      RH67156Slab16Pilot00.state39 := by
    change runO RH67156Slab16Fast00.cfg RH67156Slab16Fast00.oc 19499 RH67156Slab16Fast00.state00 = RH67156Slab16Fast00.state39
    exact RH67156Slab16Fast00.prefix11
  have h2 : runO (ArbEcon.OrderK.cfg64 (slab.cell 0).tn slab.tq) (slab.cell 0).oc 1
      RH67156Slab16Pilot00.state39 = RH67156Slab16Pilot00.state40 := by
    change runO RH67156Slab16Fast00.cfg RH67156Slab16Fast00.oc 1 RH67156Slab16Fast00.state39 = RH67156Slab16Fast00.state40
    exact RH67156Slab16Fast00.transition12
  unfold Arb4.cellOK
  dsimp only
  rw [h1, h2]
  exact pilot00_rest
end RH67156TopSlab16R016
#print axioms RH67156TopSlab16R016.cell00_checked


