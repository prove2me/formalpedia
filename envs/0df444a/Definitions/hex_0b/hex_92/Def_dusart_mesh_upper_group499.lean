-- Prove2me | Definitions.hex_0b.hex_92.Def_dusart_mesh_upper_group499
-- name    : dusart_mesh_upper_group499
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:52:10.881995+00:00
-- url     : https://prove2.me/theorems/0b92c074-5b93-463e-80a8-4afabf894995
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_1f.hex_9a.Def_dusart_mesh_upper_group499_part00
import Definitions.hex_92.hex_eb.Def_dusart_mesh_upper_group499_part01
import Definitions.hex_a2.hex_ec.Def_dusart_mesh_upper_group499_part02
import Definitions.hex_5a.hex_5f.Def_dusart_mesh_upper_group499_part03
import Definitions.hex_45.hex_22.Def_dusart_mesh_upper_group499_part04
import Definitions.hex_ab.hex_eb.Def_dusart_mesh_upper_group499_part05
import Definitions.hex_b8.hex_fc.Def_dusart_mesh_upper_group499_part06
import Definitions.hex_98.hex_0f.Def_dusart_mesh_upper_group499_part07
import Definitions.hex_e9.hex_9e.Def_dusart_mesh_upper_group499_part08
import Definitions.hex_46.hex_46.Def_dusart_mesh_upper_group499_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g499 : DusartNumeric.GenericSpec 6760554752 6777331968 6760498657715917 6777276656397123 := by
 intro S step compose
 exact (compose (g499_part0 S step @compose) (compose (g499_part1 S step @compose) (compose (g499_part2 S step @compose) (compose (g499_part3 S step @compose) (compose (g499_part4 S step @compose) (compose (g499_part5 S step @compose) (compose (g499_part6 S step @compose) (compose (g499_part7 S step @compose) (compose (g499_part8 S step @compose) (g499_part9 S step @compose))))))))))
end DusartFinitePlain


