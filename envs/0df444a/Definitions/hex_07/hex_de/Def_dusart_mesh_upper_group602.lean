-- Prove2me | Definitions.hex_07.hex_de.Def_dusart_mesh_upper_group602
-- name    : dusart_mesh_upper_group602
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:03:54.004471+00:00
-- url     : https://prove2.me/theorems/07deff2d-f792-4602-8fcf-fd6640162c70
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_40.hex_c1.Def_dusart_mesh_upper_group602_part00
import Definitions.hex_2a.hex_b8.Def_dusart_mesh_upper_group602_part01
import Definitions.hex_d6.hex_53.Def_dusart_mesh_upper_group602_part02
import Definitions.hex_dd.hex_44.Def_dusart_mesh_upper_group602_part03
import Definitions.hex_49.hex_f9.Def_dusart_mesh_upper_group602_part04
import Definitions.hex_46.hex_f6.Def_dusart_mesh_upper_group602_part05
import Definitions.hex_1e.hex_1b.Def_dusart_mesh_upper_group602_part06
import Definitions.hex_81.hex_f6.Def_dusart_mesh_upper_group602_part07
import Definitions.hex_1c.hex_09.Def_dusart_mesh_upper_group602_part08
import Definitions.hex_e1.hex_f3.Def_dusart_mesh_upper_group602_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g602 : DusartNumeric.GenericSpec 8488608000 8505385216 8488525828068548 8505311101991636 := by
 intro S step compose
 exact (compose (g602_part0 S step @compose) (compose (g602_part1 S step @compose) (compose (g602_part2 S step @compose) (compose (g602_part3 S step @compose) (compose (g602_part4 S step @compose) (compose (g602_part5 S step @compose) (compose (g602_part6 S step @compose) (compose (g602_part7 S step @compose) (compose (g602_part8 S step @compose) (g602_part9 S step @compose))))))))))
end DusartFinitePlain


