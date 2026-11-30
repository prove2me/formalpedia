-- Prove2me | Definitions.hex_e0.hex_7d.Def_dusart_mesh_upper_group582
-- name    : dusart_mesh_upper_group582
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:31.733982+00:00
-- url     : https://prove2.me/theorems/e07d3c09-e0fa-4015-9744-8d85ca35d10b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ec.hex_29.Def_dusart_mesh_upper_group582_part00
import Definitions.hex_68.hex_41.Def_dusart_mesh_upper_group582_part01
import Definitions.hex_a3.hex_59.Def_dusart_mesh_upper_group582_part02
import Definitions.hex_42.hex_93.Def_dusart_mesh_upper_group582_part03
import Definitions.hex_23.hex_59.Def_dusart_mesh_upper_group582_part04
import Definitions.hex_f2.hex_11.Def_dusart_mesh_upper_group582_part05
import Definitions.hex_01.hex_83.Def_dusart_mesh_upper_group582_part06
import Definitions.hex_8e.hex_05.Def_dusart_mesh_upper_group582_part07
import Definitions.hex_84.hex_8e.Def_dusart_mesh_upper_group582_part08
import Definitions.hex_61.hex_78.Def_dusart_mesh_upper_group582_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g582 : DusartNumeric.GenericSpec 8153063680 8169840896 8152966175228993 8169745925048880 := by
 intro S step compose
 exact (compose (g582_part0 S step @compose) (compose (g582_part1 S step @compose) (compose (g582_part2 S step @compose) (compose (g582_part3 S step @compose) (compose (g582_part4 S step @compose) (compose (g582_part5 S step @compose) (compose (g582_part6 S step @compose) (compose (g582_part7 S step @compose) (compose (g582_part8 S step @compose) (g582_part9 S step @compose))))))))))
end DusartFinitePlain


