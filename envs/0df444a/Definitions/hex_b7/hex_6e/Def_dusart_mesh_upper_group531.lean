-- Prove2me | Definitions.hex_b7.hex_6e.Def_dusart_mesh_upper_group531
-- name    : dusart_mesh_upper_group531
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:57:50.696997+00:00
-- url     : https://prove2.me/theorems/b76eb2ac-3a7d-43d3-a8c4-d325d01323e2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ff.hex_af.Def_dusart_mesh_upper_group531_part00
import Definitions.hex_dd.hex_35.Def_dusart_mesh_upper_group531_part01
import Definitions.hex_c1.hex_ff.Def_dusart_mesh_upper_group531_part02
import Definitions.hex_75.hex_44.Def_dusart_mesh_upper_group531_part03
import Definitions.hex_8c.hex_96.Def_dusart_mesh_upper_group531_part04
import Definitions.hex_50.hex_bc.Def_dusart_mesh_upper_group531_part05
import Definitions.hex_56.hex_a3.Def_dusart_mesh_upper_group531_part06
import Definitions.hex_cf.hex_1b.Def_dusart_mesh_upper_group531_part07
import Definitions.hex_56.hex_aa.Def_dusart_mesh_upper_group531_part08
import Definitions.hex_61.hex_56.Def_dusart_mesh_upper_group531_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g531 : DusartNumeric.GenericSpec 7297425664 7314202880 7297332617577867 7314096442054323 := by
 intro S step compose
 exact (compose (g531_part0 S step @compose) (compose (g531_part1 S step @compose) (compose (g531_part2 S step @compose) (compose (g531_part3 S step @compose) (compose (g531_part4 S step @compose) (compose (g531_part5 S step @compose) (compose (g531_part6 S step @compose) (compose (g531_part7 S step @compose) (compose (g531_part8 S step @compose) (g531_part9 S step @compose))))))))))
end DusartFinitePlain


