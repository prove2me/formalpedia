-- Prove2me | Definitions.hex_db.hex_09.Def_dusart_mesh_upper_group270
-- name    : dusart_mesh_upper_group270
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:06:08.57681+00:00
-- url     : https://prove2.me/theorems/db090ef7-49a4-4818-89ac-56abf5a7af7d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_68.hex_d2.Def_dusart_mesh_upper_group270_part00
import Definitions.hex_cf.hex_ee.Def_dusart_mesh_upper_group270_part01
import Definitions.hex_37.hex_2f.Def_dusart_mesh_upper_group270_part02
import Definitions.hex_31.hex_0b.Def_dusart_mesh_upper_group270_part03
import Definitions.hex_6b.hex_73.Def_dusart_mesh_upper_group270_part04
import Definitions.hex_88.hex_7e.Def_dusart_mesh_upper_group270_part05
import Definitions.hex_8a.hex_f9.Def_dusart_mesh_upper_group270_part06
import Definitions.hex_25.hex_b1.Def_dusart_mesh_upper_group270_part07
import Definitions.hex_dd.hex_67.Def_dusart_mesh_upper_group270_part08
import Definitions.hex_5f.hex_dc.Def_dusart_mesh_upper_group270_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g270 : DusartNumeric.GenericSpec 2918572288 2935349504 2918524451583222 2935310228240795 := by
 intro S step compose
 exact (compose (g270_part0 S step @compose) (compose (g270_part1 S step @compose) (compose (g270_part2 S step @compose) (compose (g270_part3 S step @compose) (compose (g270_part4 S step @compose) (compose (g270_part5 S step @compose) (compose (g270_part6 S step @compose) (compose (g270_part7 S step @compose) (compose (g270_part8 S step @compose) (g270_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g270


