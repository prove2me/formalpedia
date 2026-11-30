-- Prove2me | Definitions.hex_3d.hex_51.Def_dusart_mesh_upper_group230
-- name    : dusart_mesh_upper_group230
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:04:54.76576+00:00
-- url     : https://prove2.me/theorems/3d518e7e-19a5-450e-817e-d1bde2ca02ae
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_16.hex_df.Def_dusart_mesh_upper_group230_part00
import Definitions.hex_23.hex_c1.Def_dusart_mesh_upper_group230_part01
import Definitions.hex_43.hex_bb.Def_dusart_mesh_upper_group230_part02
import Definitions.hex_27.hex_72.Def_dusart_mesh_upper_group230_part03
import Definitions.hex_66.hex_5f.Def_dusart_mesh_upper_group230_part04
import Definitions.hex_cf.hex_43.Def_dusart_mesh_upper_group230_part05
import Definitions.hex_e9.hex_cb.Def_dusart_mesh_upper_group230_part06
import Definitions.hex_89.hex_8e.Def_dusart_mesh_upper_group230_part07
import Definitions.hex_bc.hex_2d.Def_dusart_mesh_upper_group230_part08
import Definitions.hex_22.hex_59.Def_dusart_mesh_upper_group230_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g230 : DusartNumeric.GenericSpec 2247483648 2264260864 2247432638541906 2264215531732664 := by
 intro S step compose
 exact (compose (g230_part0 S step @compose) (compose (g230_part1 S step @compose) (compose (g230_part2 S step @compose) (compose (g230_part3 S step @compose) (compose (g230_part4 S step @compose) (compose (g230_part5 S step @compose) (compose (g230_part6 S step @compose) (compose (g230_part7 S step @compose) (compose (g230_part8 S step @compose) (g230_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g230


