-- Prove2me | Definitions.hex_e5.hex_56.Def_dusart_mesh_upper_group682
-- name    : dusart_mesh_upper_group682
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:18:08.304969+00:00
-- url     : https://prove2.me/theorems/e55647aa-48f6-4b05-9357-7f71751409c5
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6f.hex_68.Def_dusart_mesh_upper_group682_part00
import Definitions.hex_73.hex_a5.Def_dusart_mesh_upper_group682_part01
import Definitions.hex_df.hex_a9.Def_dusart_mesh_upper_group682_part02
import Definitions.hex_bb.hex_8c.Def_dusart_mesh_upper_group682_part03
import Definitions.hex_96.hex_25.Def_dusart_mesh_upper_group682_part04
import Definitions.hex_c2.hex_d9.Def_dusart_mesh_upper_group682_part05
import Definitions.hex_5a.hex_ae.Def_dusart_mesh_upper_group682_part06
import Definitions.hex_ac.hex_24.Def_dusart_mesh_upper_group682_part07
import Definitions.hex_8c.hex_31.Def_dusart_mesh_upper_group682_part08
import Definitions.hex_58.hex_4b.Def_dusart_mesh_upper_group682_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g682 : DusartNumeric.GenericSpec 9830785280 9847562496 9830726043491839 9847508176138270 := by
 intro S step compose
 exact (compose (g682_part0 S step @compose) (compose (g682_part1 S step @compose) (compose (g682_part2 S step @compose) (compose (g682_part3 S step @compose) (compose (g682_part4 S step @compose) (compose (g682_part5 S step @compose) (compose (g682_part6 S step @compose) (compose (g682_part7 S step @compose) (compose (g682_part8 S step @compose) (g682_part9 S step @compose))))))))))
end DusartFinitePlain


