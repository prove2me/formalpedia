-- Prove2me | Definitions.hex_83.hex_5b.Def_dusart_mesh_upper_group149
-- name    : dusart_mesh_upper_group149
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:56:28.792102+00:00
-- url     : https://prove2.me/theorems/835b4c2c-c2aa-4127-a0d2-3d8477b64bea
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_60.hex_04.Def_dusart_mesh_upper_group149_part00
import Definitions.hex_a1.hex_f4.Def_dusart_mesh_upper_group149_part01
import Definitions.hex_99.hex_2f.Def_dusart_mesh_upper_group149_part02
import Definitions.hex_d2.hex_4f.Def_dusart_mesh_upper_group149_part03
import Definitions.hex_e9.hex_b2.Def_dusart_mesh_upper_group149_part04
import Definitions.hex_a4.hex_9a.Def_dusart_mesh_upper_group149_part05
import Definitions.hex_fc.hex_39.Def_dusart_mesh_upper_group149_part06
import Definitions.hex_bf.hex_30.Def_dusart_mesh_upper_group149_part07
import Definitions.hex_4c.hex_e1.Def_dusart_mesh_upper_group149_part08
import Definitions.hex_65.hex_4a.Def_dusart_mesh_upper_group149_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g149 : DusartNumeric.GenericSpec 888529152 905306368 888495761170712 905262834830659 := by
 intro S step compose
 exact (compose (g149_part0 S step @compose) (compose (g149_part1 S step @compose) (compose (g149_part2 S step @compose) (compose (g149_part3 S step @compose) (compose (g149_part4 S step @compose) (compose (g149_part5 S step @compose) (compose (g149_part6 S step @compose) (compose (g149_part7 S step @compose) (compose (g149_part8 S step @compose) (g149_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g149


