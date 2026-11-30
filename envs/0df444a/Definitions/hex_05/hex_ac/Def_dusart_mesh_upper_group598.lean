-- Prove2me | Definitions.hex_05.hex_ac.Def_dusart_mesh_upper_group598
-- name    : dusart_mesh_upper_group598
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:05:46.177118+00:00
-- url     : https://prove2.me/theorems/05ac4d1c-82b6-4526-bf4f-1e01573e2eae
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_eb.hex_18.Def_dusart_mesh_upper_group598_part00
import Definitions.hex_1f.hex_8b.Def_dusart_mesh_upper_group598_part01
import Definitions.hex_2d.hex_36.Def_dusart_mesh_upper_group598_part02
import Definitions.hex_86.hex_19.Def_dusart_mesh_upper_group598_part03
import Definitions.hex_dc.hex_d8.Def_dusart_mesh_upper_group598_part04
import Definitions.hex_a8.hex_20.Def_dusart_mesh_upper_group598_part05
import Definitions.hex_07.hex_70.Def_dusart_mesh_upper_group598_part06
import Definitions.hex_95.hex_81.Def_dusart_mesh_upper_group598_part07
import Definitions.hex_88.hex_f9.Def_dusart_mesh_upper_group598_part08
import Definitions.hex_a3.hex_90.Def_dusart_mesh_upper_group598_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g598 : DusartNumeric.GenericSpec 8421499136 8438276352 8421428667497443 8438220073381258 := by
 intro S step compose
 exact (compose (g598_part0 S step @compose) (compose (g598_part1 S step @compose) (compose (g598_part2 S step @compose) (compose (g598_part3 S step @compose) (compose (g598_part4 S step @compose) (compose (g598_part5 S step @compose) (compose (g598_part6 S step @compose) (compose (g598_part7 S step @compose) (compose (g598_part8 S step @compose) (g598_part9 S step @compose))))))))))
end DusartFinitePlain


