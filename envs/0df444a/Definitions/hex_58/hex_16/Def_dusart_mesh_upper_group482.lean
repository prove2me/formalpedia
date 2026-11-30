-- Prove2me | Definitions.hex_58.hex_16.Def_dusart_mesh_upper_group482
-- name    : dusart_mesh_upper_group482
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:50:12.662253+00:00
-- url     : https://prove2.me/theorems/5816e8ef-833f-47d8-9131-965a56eab08a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_9c.hex_6e.Def_dusart_mesh_upper_group482_part00
import Definitions.hex_fe.hex_8d.Def_dusart_mesh_upper_group482_part01
import Definitions.hex_50.hex_2d.Def_dusart_mesh_upper_group482_part02
import Definitions.hex_17.hex_6f.Def_dusart_mesh_upper_group482_part03
import Definitions.hex_82.hex_64.Def_dusart_mesh_upper_group482_part04
import Definitions.hex_1b.hex_42.Def_dusart_mesh_upper_group482_part05
import Definitions.hex_ac.hex_70.Def_dusart_mesh_upper_group482_part06
import Definitions.hex_b9.hex_2a.Def_dusart_mesh_upper_group482_part07
import Definitions.hex_3c.hex_ef.Def_dusart_mesh_upper_group482_part08
import Definitions.hex_a5.hex_db.Def_dusart_mesh_upper_group482_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g482 : DusartNumeric.GenericSpec 6475342080 6492119296 6475245243018944 6492022894888532 := by
 intro S step compose
 exact (compose (g482_part0 S step @compose) (compose (g482_part1 S step @compose) (compose (g482_part2 S step @compose) (compose (g482_part3 S step @compose) (compose (g482_part4 S step @compose) (compose (g482_part5 S step @compose) (compose (g482_part6 S step @compose) (compose (g482_part7 S step @compose) (compose (g482_part8 S step @compose) (g482_part9 S step @compose))))))))))
end DusartFinitePlain


