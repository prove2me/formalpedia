-- Prove2me | Definitions.hex_d2.hex_3a.Def_dusart_mesh_upper_group249
-- name    : dusart_mesh_upper_group249
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:06:23.96493+00:00
-- url     : https://prove2.me/theorems/d23a48dd-8609-4623-bd26-43b770b374cd
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_9a.hex_29.Def_dusart_mesh_upper_group249_part00
import Definitions.hex_4c.hex_79.Def_dusart_mesh_upper_group249_part01
import Definitions.hex_12.hex_ff.Def_dusart_mesh_upper_group249_part02
import Definitions.hex_b8.hex_13.Def_dusart_mesh_upper_group249_part03
import Definitions.hex_89.hex_22.Def_dusart_mesh_upper_group249_part04
import Definitions.hex_f7.hex_57.Def_dusart_mesh_upper_group249_part05
import Definitions.hex_b3.hex_94.Def_dusart_mesh_upper_group249_part06
import Definitions.hex_f7.hex_a9.Def_dusart_mesh_upper_group249_part07
import Definitions.hex_4e.hex_26.Def_dusart_mesh_upper_group249_part08
import Definitions.hex_bc.hex_b5.Def_dusart_mesh_upper_group249_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g249 : DusartNumeric.GenericSpec 2566250752 2583027968 2566221691199887 2583006060654245 := by
 intro S step compose
 exact (compose (g249_part0 S step @compose) (compose (g249_part1 S step @compose) (compose (g249_part2 S step @compose) (compose (g249_part3 S step @compose) (compose (g249_part4 S step @compose) (compose (g249_part5 S step @compose) (compose (g249_part6 S step @compose) (compose (g249_part7 S step @compose) (compose (g249_part8 S step @compose) (g249_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g249


