-- Prove2me | Definitions.hex_95.hex_d7.Def_dusart_mesh_upper_group485
-- name    : dusart_mesh_upper_group485
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:50:03.993096+00:00
-- url     : https://prove2.me/theorems/95d74be3-773c-425d-877a-7408bcd80a57
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_77.hex_94.Def_dusart_mesh_upper_group485_part00
import Definitions.hex_18.hex_08.Def_dusart_mesh_upper_group485_part01
import Definitions.hex_21.hex_94.Def_dusart_mesh_upper_group485_part02
import Definitions.hex_17.hex_6e.Def_dusart_mesh_upper_group485_part03
import Definitions.hex_13.hex_32.Def_dusart_mesh_upper_group485_part04
import Definitions.hex_05.hex_f7.Def_dusart_mesh_upper_group485_part05
import Definitions.hex_d1.hex_2e.Def_dusart_mesh_upper_group485_part06
import Definitions.hex_dd.hex_8b.Def_dusart_mesh_upper_group485_part07
import Definitions.hex_22.hex_ff.Def_dusart_mesh_upper_group485_part08
import Definitions.hex_bf.hex_e7.Def_dusart_mesh_upper_group485_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g485 : DusartNumeric.GenericSpec 6525673728 6542450944 6525602548389890 6542381060521853 := by
 intro S step compose
 exact (compose (g485_part0 S step @compose) (compose (g485_part1 S step @compose) (compose (g485_part2 S step @compose) (compose (g485_part3 S step @compose) (compose (g485_part4 S step @compose) (compose (g485_part5 S step @compose) (compose (g485_part6 S step @compose) (compose (g485_part7 S step @compose) (compose (g485_part8 S step @compose) (g485_part9 S step @compose))))))))))
end DusartFinitePlain


