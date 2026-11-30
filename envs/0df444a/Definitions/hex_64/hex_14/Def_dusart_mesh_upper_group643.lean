-- Prove2me | Definitions.hex_64.hex_14.Def_dusart_mesh_upper_group643
-- name    : dusart_mesh_upper_group643
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:05:33.879887+00:00
-- url     : https://prove2.me/theorems/6414fe07-bcce-4e8e-9255-925dbbb6d111
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_dc.hex_d2.Def_dusart_mesh_upper_group643_part00
import Definitions.hex_af.hex_bc.Def_dusart_mesh_upper_group643_part01
import Definitions.hex_61.hex_76.Def_dusart_mesh_upper_group643_part02
import Definitions.hex_43.hex_0c.Def_dusart_mesh_upper_group643_part03
import Definitions.hex_7f.hex_fe.Def_dusart_mesh_upper_group643_part04
import Definitions.hex_e1.hex_4a.Def_dusart_mesh_upper_group643_part05
import Definitions.hex_01.hex_5d.Def_dusart_mesh_upper_group643_part06
import Definitions.hex_3a.hex_ed.Def_dusart_mesh_upper_group643_part07
import Definitions.hex_a3.hex_44.Def_dusart_mesh_upper_group643_part08
import Definitions.hex_3d.hex_cf.Def_dusart_mesh_upper_group643_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g643 : DusartNumeric.GenericSpec 9176473856 9193251072 9176361435348381 9193124440125327 := by
 intro S step compose
 exact (compose (g643_part0 S step @compose) (compose (g643_part1 S step @compose) (compose (g643_part2 S step @compose) (compose (g643_part3 S step @compose) (compose (g643_part4 S step @compose) (compose (g643_part5 S step @compose) (compose (g643_part6 S step @compose) (compose (g643_part7 S step @compose) (compose (g643_part8 S step @compose) (g643_part9 S step @compose))))))))))
end DusartFinitePlain


