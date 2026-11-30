-- Prove2me | Definitions.hex_28.hex_55.Def_dusart_mesh_upper_group438
-- name    : dusart_mesh_upper_group438
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:35.911993+00:00
-- url     : https://prove2.me/theorems/28555eda-d90a-4361-a5c6-784b5f1521bf
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_5c.hex_69.Def_dusart_mesh_upper_group438_part00
import Definitions.hex_8b.hex_81.Def_dusart_mesh_upper_group438_part01
import Definitions.hex_4d.hex_f9.Def_dusart_mesh_upper_group438_part02
import Definitions.hex_d9.hex_38.Def_dusart_mesh_upper_group438_part03
import Definitions.hex_43.hex_fa.Def_dusart_mesh_upper_group438_part04
import Definitions.hex_b9.hex_d0.Def_dusart_mesh_upper_group438_part05
import Definitions.hex_54.hex_1a.Def_dusart_mesh_upper_group438_part06
import Definitions.hex_1e.hex_de.Def_dusart_mesh_upper_group438_part07
import Definitions.hex_93.hex_b5.Def_dusart_mesh_upper_group438_part08
import Definitions.hex_31.hex_ce.Def_dusart_mesh_upper_group438_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g438 : DusartNumeric.GenericSpec 5737144576 5753921792 5737092967516568 5753877238288083 := by
 intro S step compose
 exact (compose (g438_part0 S step @compose) (compose (g438_part1 S step @compose) (compose (g438_part2 S step @compose) (compose (g438_part3 S step @compose) (compose (g438_part4 S step @compose) (compose (g438_part5 S step @compose) (compose (g438_part6 S step @compose) (compose (g438_part7 S step @compose) (compose (g438_part8 S step @compose) (g438_part9 S step @compose))))))))))
end DusartFinitePlain


