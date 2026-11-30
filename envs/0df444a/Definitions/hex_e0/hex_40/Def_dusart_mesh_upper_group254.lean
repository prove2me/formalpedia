-- Prove2me | Definitions.hex_e0.hex_40.Def_dusart_mesh_upper_group254
-- name    : dusart_mesh_upper_group254
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:05:25.185716+00:00
-- url     : https://prove2.me/theorems/e0408865-0642-48d9-b29e-b8ffc65dffa2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d1.hex_5a.Def_dusart_mesh_upper_group254_part00
import Definitions.hex_b2.hex_90.Def_dusart_mesh_upper_group254_part01
import Definitions.hex_d2.hex_4b.Def_dusart_mesh_upper_group254_part02
import Definitions.hex_27.hex_53.Def_dusart_mesh_upper_group254_part03
import Definitions.hex_9b.hex_25.Def_dusart_mesh_upper_group254_part04
import Definitions.hex_ec.hex_13.Def_dusart_mesh_upper_group254_part05
import Definitions.hex_81.hex_30.Def_dusart_mesh_upper_group254_part06
import Definitions.hex_0e.hex_77.Def_dusart_mesh_upper_group254_part07
import Definitions.hex_93.hex_1e.Def_dusart_mesh_upper_group254_part08
import Definitions.hex_fa.hex_f6.Def_dusart_mesh_upper_group254_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g254 : DusartNumeric.GenericSpec 2650136832 2666914048 2650096169325133 2666869196948663 := by
 intro S step compose
 exact (compose (g254_part0 S step @compose) (compose (g254_part1 S step @compose) (compose (g254_part2 S step @compose) (compose (g254_part3 S step @compose) (compose (g254_part4 S step @compose) (compose (g254_part5 S step @compose) (compose (g254_part6 S step @compose) (compose (g254_part7 S step @compose) (compose (g254_part8 S step @compose) (g254_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g254


