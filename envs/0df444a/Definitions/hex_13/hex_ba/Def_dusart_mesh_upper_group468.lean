-- Prove2me | Definitions.hex_13.hex_ba.Def_dusart_mesh_upper_group468
-- name    : dusart_mesh_upper_group468
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:50:11.806982+00:00
-- url     : https://prove2.me/theorems/13ba6975-c122-46b3-93a7-0cfd86cf93df
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_57.hex_45.Def_dusart_mesh_upper_group468_part00
import Definitions.hex_2c.hex_4b.Def_dusart_mesh_upper_group468_part01
import Definitions.hex_2d.hex_7d.Def_dusart_mesh_upper_group468_part02
import Definitions.hex_10.hex_ca.Def_dusart_mesh_upper_group468_part03
import Definitions.hex_3c.hex_00.Def_dusart_mesh_upper_group468_part04
import Definitions.hex_4f.hex_c5.Def_dusart_mesh_upper_group468_part05
import Definitions.hex_1c.hex_ac.Def_dusart_mesh_upper_group468_part06
import Definitions.hex_da.hex_ba.Def_dusart_mesh_upper_group468_part07
import Definitions.hex_8a.hex_71.Def_dusart_mesh_upper_group468_part08
import Definitions.hex_b5.hex_ae.Def_dusart_mesh_upper_group468_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g468 : DusartNumeric.GenericSpec 6240461056 6257238272 6240415750874133 6257181700861228 := by
 intro S step compose
 exact (compose (g468_part0 S step @compose) (compose (g468_part1 S step @compose) (compose (g468_part2 S step @compose) (compose (g468_part3 S step @compose) (compose (g468_part4 S step @compose) (compose (g468_part5 S step @compose) (compose (g468_part6 S step @compose) (compose (g468_part7 S step @compose) (compose (g468_part8 S step @compose) (g468_part9 S step @compose))))))))))
end DusartFinitePlain


