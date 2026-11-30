-- Prove2me | Definitions.hex_e0.hex_e8.Def_dusart_mesh_upper_group442
-- name    : dusart_mesh_upper_group442
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:24.527973+00:00
-- url     : https://prove2.me/theorems/e0e84ccd-0e34-429d-8b23-15e6dab103a3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4c.hex_d6.Def_dusart_mesh_upper_group442_part00
import Definitions.hex_93.hex_66.Def_dusart_mesh_upper_group442_part01
import Definitions.hex_b3.hex_d2.Def_dusart_mesh_upper_group442_part02
import Definitions.hex_3e.hex_d3.Def_dusart_mesh_upper_group442_part03
import Definitions.hex_5a.hex_d9.Def_dusart_mesh_upper_group442_part04
import Definitions.hex_9a.hex_6e.Def_dusart_mesh_upper_group442_part05
import Definitions.hex_9f.hex_21.Def_dusart_mesh_upper_group442_part06
import Definitions.hex_bd.hex_4e.Def_dusart_mesh_upper_group442_part07
import Definitions.hex_a8.hex_3a.Def_dusart_mesh_upper_group442_part08
import Definitions.hex_9a.hex_62.Def_dusart_mesh_upper_group442_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g442 : DusartNumeric.GenericSpec 5804253440 5821030656 5804192811476465 5820967656865890 := by
 intro S step compose
 exact (compose (g442_part0 S step @compose) (compose (g442_part1 S step @compose) (compose (g442_part2 S step @compose) (compose (g442_part3 S step @compose) (compose (g442_part4 S step @compose) (compose (g442_part5 S step @compose) (compose (g442_part6 S step @compose) (compose (g442_part7 S step @compose) (compose (g442_part8 S step @compose) (g442_part9 S step @compose))))))))))
end DusartFinitePlain


