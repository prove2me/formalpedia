-- Prove2me | Definitions.hex_63.hex_08.Def_dusart_mesh_upper_group181
-- name    : dusart_mesh_upper_group181
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:00:29.562805+00:00
-- url     : https://prove2.me/theorems/6308c4fc-808d-41ff-84e0-840146c6cae7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0f.hex_89.Def_dusart_mesh_upper_group181_part00
import Definitions.hex_50.hex_0a.Def_dusart_mesh_upper_group181_part01
import Definitions.hex_63.hex_34.Def_dusart_mesh_upper_group181_part02
import Definitions.hex_6a.hex_97.Def_dusart_mesh_upper_group181_part03
import Definitions.hex_21.hex_54.Def_dusart_mesh_upper_group181_part04
import Definitions.hex_43.hex_a1.Def_dusart_mesh_upper_group181_part05
import Definitions.hex_54.hex_c2.Def_dusart_mesh_upper_group181_part06
import Definitions.hex_da.hex_98.Def_dusart_mesh_upper_group181_part07
import Definitions.hex_1e.hex_2d.Def_dusart_mesh_upper_group181_part08
import Definitions.hex_59.hex_cf.Def_dusart_mesh_upper_group181_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g181 : DusartNumeric.GenericSpec 1425400064 1442177280 1425358807760858 1442131240492788 := by
 intro S step compose
 exact (compose (g181_part0 S step @compose) (compose (g181_part1 S step @compose) (compose (g181_part2 S step @compose) (compose (g181_part3 S step @compose) (compose (g181_part4 S step @compose) (compose (g181_part5 S step @compose) (compose (g181_part6 S step @compose) (compose (g181_part7 S step @compose) (compose (g181_part8 S step @compose) (g181_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g181


