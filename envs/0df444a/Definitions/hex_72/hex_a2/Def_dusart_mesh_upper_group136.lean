-- Prove2me | Definitions.hex_72.hex_a2.Def_dusart_mesh_upper_group136
-- name    : dusart_mesh_upper_group136
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:55:44.475691+00:00
-- url     : https://prove2.me/theorems/72a2f3f0-0cb7-4909-a91f-c004675f9d25
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d3.hex_d0.Def_dusart_mesh_upper_group136_part00
import Definitions.hex_68.hex_b4.Def_dusart_mesh_upper_group136_part01
import Definitions.hex_d9.hex_cf.Def_dusart_mesh_upper_group136_part02
import Definitions.hex_9f.hex_ff.Def_dusart_mesh_upper_group136_part03
import Definitions.hex_27.hex_26.Def_dusart_mesh_upper_group136_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g136 : DusartNumeric.GenericSpec 737534208 745922816 737506337178899 745897095208335 := by
 intro S step compose
 exact (compose (g136_part0 S step @compose) (compose (g136_part1 S step @compose) (compose (g136_part2 S step @compose) (compose (g136_part3 S step @compose) (g136_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g136


