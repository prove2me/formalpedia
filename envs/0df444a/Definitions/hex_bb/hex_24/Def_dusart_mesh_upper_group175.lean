-- Prove2me | Definitions.hex_bb.hex_24.Def_dusart_mesh_upper_group175
-- name    : dusart_mesh_upper_group175
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:58:59.473386+00:00
-- url     : https://prove2.me/theorems/bb240395-35a5-4abc-bddf-12d4b660cce3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f2.hex_18.Def_dusart_mesh_upper_group175_part00
import Definitions.hex_b3.hex_4e.Def_dusart_mesh_upper_group175_part01
import Definitions.hex_ca.hex_00.Def_dusart_mesh_upper_group175_part02
import Definitions.hex_3e.hex_25.Def_dusart_mesh_upper_group175_part03
import Definitions.hex_7a.hex_cc.Def_dusart_mesh_upper_group175_part04
import Definitions.hex_58.hex_68.Def_dusart_mesh_upper_group175_part05
import Definitions.hex_c6.hex_33.Def_dusart_mesh_upper_group175_part06
import Definitions.hex_c3.hex_ee.Def_dusart_mesh_upper_group175_part07
import Definitions.hex_de.hex_6f.Def_dusart_mesh_upper_group175_part08
import Definitions.hex_37.hex_8a.Def_dusart_mesh_upper_group175_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g175 : DusartNumeric.GenericSpec 1324736768 1341513984 1324692615871163 1341477969563958 := by
 intro S step compose
 exact (compose (g175_part0 S step @compose) (compose (g175_part1 S step @compose) (compose (g175_part2 S step @compose) (compose (g175_part3 S step @compose) (compose (g175_part4 S step @compose) (compose (g175_part5 S step @compose) (compose (g175_part6 S step @compose) (compose (g175_part7 S step @compose) (compose (g175_part8 S step @compose) (g175_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g175


