-- Prove2me | Definitions.hex_93.hex_ee.Def_dusart_mesh_upper_group258
-- name    : dusart_mesh_upper_group258
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:03:10.150975+00:00
-- url     : https://prove2.me/theorems/93ee503a-d278-4e27-a3da-e89b31554268
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_bd.hex_65.Def_dusart_mesh_upper_group258_part00
import Definitions.hex_09.hex_77.Def_dusart_mesh_upper_group258_part01
import Definitions.hex_b7.hex_3d.Def_dusart_mesh_upper_group258_part02
import Definitions.hex_66.hex_fe.Def_dusart_mesh_upper_group258_part03
import Definitions.hex_48.hex_fd.Def_dusart_mesh_upper_group258_part04
import Definitions.hex_ee.hex_32.Def_dusart_mesh_upper_group258_part05
import Definitions.hex_27.hex_28.Def_dusart_mesh_upper_group258_part06
import Definitions.hex_57.hex_fe.Def_dusart_mesh_upper_group258_part07
import Definitions.hex_25.hex_64.Def_dusart_mesh_upper_group258_part08
import Definitions.hex_52.hex_da.Def_dusart_mesh_upper_group258_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g258 : DusartNumeric.GenericSpec 2717245696 2734022912 2717213268728842 2733978841949255 := by
 intro S step compose
 exact (compose (g258_part0 S step @compose) (compose (g258_part1 S step @compose) (compose (g258_part2 S step @compose) (compose (g258_part3 S step @compose) (compose (g258_part4 S step @compose) (compose (g258_part5 S step @compose) (compose (g258_part6 S step @compose) (compose (g258_part7 S step @compose) (compose (g258_part8 S step @compose) (g258_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g258


