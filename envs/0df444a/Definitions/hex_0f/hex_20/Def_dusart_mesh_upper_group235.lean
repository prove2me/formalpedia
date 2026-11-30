-- Prove2me | Definitions.hex_0f.hex_20.Def_dusart_mesh_upper_group235
-- name    : dusart_mesh_upper_group235
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:04:16.667993+00:00
-- url     : https://prove2.me/theorems/0f20e4fb-0d99-4855-9409-41722795729a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_9b.hex_93.Def_dusart_mesh_upper_group235_part00
import Definitions.hex_92.hex_f7.Def_dusart_mesh_upper_group235_part01
import Definitions.hex_d9.hex_c2.Def_dusart_mesh_upper_group235_part02
import Definitions.hex_23.hex_fc.Def_dusart_mesh_upper_group235_part03
import Definitions.hex_1c.hex_91.Def_dusart_mesh_upper_group235_part04
import Definitions.hex_b7.hex_b1.Def_dusart_mesh_upper_group235_part05
import Definitions.hex_1f.hex_0c.Def_dusart_mesh_upper_group235_part06
import Definitions.hex_66.hex_e9.Def_dusart_mesh_upper_group235_part07
import Definitions.hex_ba.hex_0f.Def_dusart_mesh_upper_group235_part08
import Definitions.hex_4b.hex_bb.Def_dusart_mesh_upper_group235_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g235 : DusartNumeric.GenericSpec 2331369728 2348146944 2331331302464885 2348105604347319 := by
 intro S step compose
 exact (compose (g235_part0 S step @compose) (compose (g235_part1 S step @compose) (compose (g235_part2 S step @compose) (compose (g235_part3 S step @compose) (compose (g235_part4 S step @compose) (compose (g235_part5 S step @compose) (compose (g235_part6 S step @compose) (compose (g235_part7 S step @compose) (compose (g235_part8 S step @compose) (g235_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g235


