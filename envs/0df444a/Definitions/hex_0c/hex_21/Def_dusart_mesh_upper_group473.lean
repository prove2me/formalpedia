-- Prove2me | Definitions.hex_0c.hex_21.Def_dusart_mesh_upper_group473
-- name    : dusart_mesh_upper_group473
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:26.486714+00:00
-- url     : https://prove2.me/theorems/0c212176-498d-4383-aeee-7d212eb2fa54
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_db.hex_42.Def_dusart_mesh_upper_group473_part00
import Definitions.hex_54.hex_b7.Def_dusart_mesh_upper_group473_part01
import Definitions.hex_1a.hex_af.Def_dusart_mesh_upper_group473_part02
import Definitions.hex_bd.hex_96.Def_dusart_mesh_upper_group473_part03
import Definitions.hex_3f.hex_ae.Def_dusart_mesh_upper_group473_part04
import Definitions.hex_23.hex_66.Def_dusart_mesh_upper_group473_part05
import Definitions.hex_eb.hex_a8.Def_dusart_mesh_upper_group473_part06
import Definitions.hex_c2.hex_74.Def_dusart_mesh_upper_group473_part07
import Definitions.hex_d0.hex_0a.Def_dusart_mesh_upper_group473_part08
import Definitions.hex_5d.hex_49.Def_dusart_mesh_upper_group473_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g473 : DusartNumeric.GenericSpec 6324347136 6341124352 6324305511144393 6341072434901919 := by
 intro S step compose
 exact (compose (g473_part0 S step @compose) (compose (g473_part1 S step @compose) (compose (g473_part2 S step @compose) (compose (g473_part3 S step @compose) (compose (g473_part4 S step @compose) (compose (g473_part5 S step @compose) (compose (g473_part6 S step @compose) (compose (g473_part7 S step @compose) (compose (g473_part8 S step @compose) (g473_part9 S step @compose))))))))))
end DusartFinitePlain


