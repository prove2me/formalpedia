-- Prove2me | Definitions.hex_f9.hex_bf.Def_dusart_mesh_upper_group178
-- name    : dusart_mesh_upper_group178
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:59:20.080046+00:00
-- url     : https://prove2.me/theorems/f9bf61de-54d3-4a77-b176-51785d6e1d70
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_da.hex_98.Def_dusart_mesh_upper_group178_part00
import Definitions.hex_49.hex_cc.Def_dusart_mesh_upper_group178_part01
import Definitions.hex_95.hex_0a.Def_dusart_mesh_upper_group178_part02
import Definitions.hex_1b.hex_41.Def_dusart_mesh_upper_group178_part03
import Definitions.hex_18.hex_15.Def_dusart_mesh_upper_group178_part04
import Definitions.hex_c0.hex_4a.Def_dusart_mesh_upper_group178_part05
import Definitions.hex_24.hex_87.Def_dusart_mesh_upper_group178_part06
import Definitions.hex_ef.hex_0a.Def_dusart_mesh_upper_group178_part07
import Definitions.hex_5c.hex_01.Def_dusart_mesh_upper_group178_part08
import Definitions.hex_07.hex_55.Def_dusart_mesh_upper_group178_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g178 : DusartNumeric.GenericSpec 1375068416 1391845632 1375037742016640 1391814207420695 := by
 intro S step compose
 exact (compose (g178_part0 S step @compose) (compose (g178_part1 S step @compose) (compose (g178_part2 S step @compose) (compose (g178_part3 S step @compose) (compose (g178_part4 S step @compose) (compose (g178_part5 S step @compose) (compose (g178_part6 S step @compose) (compose (g178_part7 S step @compose) (compose (g178_part8 S step @compose) (g178_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g178


