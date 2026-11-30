-- Prove2me | Definitions.hex_81.hex_96.Def_dusart_mesh_upper_group660
-- name    : dusart_mesh_upper_group660
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:13:30.829987+00:00
-- url     : https://prove2.me/theorems/8196866e-8533-46c0-b354-47f44ec1c378
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_93.hex_49.Def_dusart_mesh_upper_group660_part00
import Definitions.hex_ee.hex_48.Def_dusart_mesh_upper_group660_part01
import Definitions.hex_63.hex_9a.Def_dusart_mesh_upper_group660_part02
import Definitions.hex_71.hex_d8.Def_dusart_mesh_upper_group660_part03
import Definitions.hex_31.hex_cd.Def_dusart_mesh_upper_group660_part04
import Definitions.hex_0e.hex_d2.Def_dusart_mesh_upper_group660_part05
import Definitions.hex_af.hex_59.Def_dusart_mesh_upper_group660_part06
import Definitions.hex_46.hex_30.Def_dusart_mesh_upper_group660_part07
import Definitions.hex_de.hex_d7.Def_dusart_mesh_upper_group660_part08
import Definitions.hex_75.hex_a2.Def_dusart_mesh_upper_group660_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g660 : DusartNumeric.GenericSpec 9461686528 9478463744 9461601859072932 9478373058441958 := by
 intro S step compose
 exact (compose (g660_part0 S step @compose) (compose (g660_part1 S step @compose) (compose (g660_part2 S step @compose) (compose (g660_part3 S step @compose) (compose (g660_part4 S step @compose) (compose (g660_part5 S step @compose) (compose (g660_part6 S step @compose) (compose (g660_part7 S step @compose) (compose (g660_part8 S step @compose) (g660_part9 S step @compose))))))))))
end DusartFinitePlain


