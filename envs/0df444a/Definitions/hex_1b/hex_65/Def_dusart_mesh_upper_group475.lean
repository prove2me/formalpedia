-- Prove2me | Definitions.hex_1b.hex_65.Def_dusart_mesh_upper_group475
-- name    : dusart_mesh_upper_group475
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:47.048715+00:00
-- url     : https://prove2.me/theorems/1b651a68-a5a2-4c88-b1af-7fcb3f6390d5
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_24.hex_5e.Def_dusart_mesh_upper_group475_part00
import Definitions.hex_dd.hex_21.Def_dusart_mesh_upper_group475_part01
import Definitions.hex_db.hex_42.Def_dusart_mesh_upper_group475_part02
import Definitions.hex_2b.hex_57.Def_dusart_mesh_upper_group475_part03
import Definitions.hex_da.hex_87.Def_dusart_mesh_upper_group475_part04
import Definitions.hex_a7.hex_8a.Def_dusart_mesh_upper_group475_part05
import Definitions.hex_db.hex_3e.Def_dusart_mesh_upper_group475_part06
import Definitions.hex_d9.hex_d2.Def_dusart_mesh_upper_group475_part07
import Definitions.hex_5f.hex_f9.Def_dusart_mesh_upper_group475_part08
import Definitions.hex_4a.hex_5f.Def_dusart_mesh_upper_group475_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g475 : DusartNumeric.GenericSpec 6357901568 6374678784 6357836448288538 6374620955509073 := by
 intro S step compose
 exact (compose (g475_part0 S step @compose) (compose (g475_part1 S step @compose) (compose (g475_part2 S step @compose) (compose (g475_part3 S step @compose) (compose (g475_part4 S step @compose) (compose (g475_part5 S step @compose) (compose (g475_part6 S step @compose) (compose (g475_part7 S step @compose) (compose (g475_part8 S step @compose) (g475_part9 S step @compose))))))))))
end DusartFinitePlain


