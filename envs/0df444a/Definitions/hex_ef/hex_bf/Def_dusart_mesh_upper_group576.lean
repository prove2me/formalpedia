-- Prove2me | Definitions.hex_ef.hex_bf.Def_dusart_mesh_upper_group576
-- name    : dusart_mesh_upper_group576
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:59:31.649981+00:00
-- url     : https://prove2.me/theorems/efbf6caa-ef7b-447c-928e-1038832ebc49
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_82.hex_74.Def_dusart_mesh_upper_group576_part00
import Definitions.hex_7b.hex_51.Def_dusart_mesh_upper_group576_part01
import Definitions.hex_95.hex_34.Def_dusart_mesh_upper_group576_part02
import Definitions.hex_99.hex_dd.Def_dusart_mesh_upper_group576_part03
import Definitions.hex_33.hex_4c.Def_dusart_mesh_upper_group576_part04
import Definitions.hex_60.hex_f1.Def_dusart_mesh_upper_group576_part05
import Definitions.hex_12.hex_5e.Def_dusart_mesh_upper_group576_part06
import Definitions.hex_53.hex_5d.Def_dusart_mesh_upper_group576_part07
import Definitions.hex_98.hex_ee.Def_dusart_mesh_upper_group576_part08
import Definitions.hex_e7.hex_94.Def_dusart_mesh_upper_group576_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g576 : DusartNumeric.GenericSpec 8052400384 8069177600 8052306946255057 8069086353756685 := by
 intro S step compose
 exact (compose (g576_part0 S step @compose) (compose (g576_part1 S step @compose) (compose (g576_part2 S step @compose) (compose (g576_part3 S step @compose) (compose (g576_part4 S step @compose) (compose (g576_part5 S step @compose) (compose (g576_part6 S step @compose) (compose (g576_part7 S step @compose) (compose (g576_part8 S step @compose) (g576_part9 S step @compose))))))))))
end DusartFinitePlain


