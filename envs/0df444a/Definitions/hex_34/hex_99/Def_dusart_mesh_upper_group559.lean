-- Prove2me | Definitions.hex_34.hex_99.Def_dusart_mesh_upper_group559
-- name    : dusart_mesh_upper_group559
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:57.983977+00:00
-- url     : https://prove2.me/theorems/349919a8-00ad-4426-93ac-302f2853c8ea
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_2e.hex_9a.Def_dusart_mesh_upper_group559_part00
import Definitions.hex_e3.hex_29.Def_dusart_mesh_upper_group559_part01
import Definitions.hex_25.hex_ce.Def_dusart_mesh_upper_group559_part02
import Definitions.hex_a3.hex_d2.Def_dusart_mesh_upper_group559_part03
import Definitions.hex_2d.hex_9e.Def_dusart_mesh_upper_group559_part04
import Definitions.hex_de.hex_91.Def_dusart_mesh_upper_group559_part05
import Definitions.hex_97.hex_41.Def_dusart_mesh_upper_group559_part06
import Definitions.hex_5a.hex_fc.Def_dusart_mesh_upper_group559_part07
import Definitions.hex_54.hex_35.Def_dusart_mesh_upper_group559_part08
import Definitions.hex_37.hex_8f.Def_dusart_mesh_upper_group559_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g559 : DusartNumeric.GenericSpec 7767187712 7783964928 7767057359357731 7783844770508928 := by
 intro S step compose
 exact (compose (g559_part0 S step @compose) (compose (g559_part1 S step @compose) (compose (g559_part2 S step @compose) (compose (g559_part3 S step @compose) (compose (g559_part4 S step @compose) (compose (g559_part5 S step @compose) (compose (g559_part6 S step @compose) (compose (g559_part7 S step @compose) (compose (g559_part8 S step @compose) (g559_part9 S step @compose))))))))))
end DusartFinitePlain


