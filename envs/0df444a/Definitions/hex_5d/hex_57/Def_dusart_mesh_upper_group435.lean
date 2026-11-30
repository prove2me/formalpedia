-- Prove2me | Definitions.hex_5d.hex_57.Def_dusart_mesh_upper_group435
-- name    : dusart_mesh_upper_group435
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:46.939692+00:00
-- url     : https://prove2.me/theorems/5d57dcdd-6a1e-4bd7-8989-cf2f0b528e0a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_fb.hex_6d.Def_dusart_mesh_upper_group435_part00
import Definitions.hex_e8.hex_e2.Def_dusart_mesh_upper_group435_part01
import Definitions.hex_de.hex_72.Def_dusart_mesh_upper_group435_part02
import Definitions.hex_c1.hex_b8.Def_dusart_mesh_upper_group435_part03
import Definitions.hex_8d.hex_41.Def_dusart_mesh_upper_group435_part04
import Definitions.hex_99.hex_79.Def_dusart_mesh_upper_group435_part05
import Definitions.hex_0c.hex_f1.Def_dusart_mesh_upper_group435_part06
import Definitions.hex_0d.hex_bf.Def_dusart_mesh_upper_group435_part07
import Definitions.hex_fa.hex_94.Def_dusart_mesh_upper_group435_part08
import Definitions.hex_83.hex_7a.Def_dusart_mesh_upper_group435_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g435 : DusartNumeric.GenericSpec 5686812928 5703590144 5686771908662742 5703533322065311 := by
 intro S step compose
 exact (compose (g435_part0 S step @compose) (compose (g435_part1 S step @compose) (compose (g435_part2 S step @compose) (compose (g435_part3 S step @compose) (compose (g435_part4 S step @compose) (compose (g435_part5 S step @compose) (compose (g435_part6 S step @compose) (compose (g435_part7 S step @compose) (compose (g435_part8 S step @compose) (g435_part9 S step @compose))))))))))
end DusartFinitePlain


