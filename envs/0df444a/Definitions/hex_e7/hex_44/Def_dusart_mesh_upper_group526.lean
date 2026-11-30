-- Prove2me | Definitions.hex_e7.hex_44.Def_dusart_mesh_upper_group526
-- name    : dusart_mesh_upper_group526
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:13.826202+00:00
-- url     : https://prove2.me/theorems/e744b944-2f1a-419f-b19e-3ea941765178
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_64.hex_c0.Def_dusart_mesh_upper_group526_part00
import Definitions.hex_81.hex_6f.Def_dusart_mesh_upper_group526_part01
import Definitions.hex_fd.hex_e2.Def_dusart_mesh_upper_group526_part02
import Definitions.hex_d7.hex_07.Def_dusart_mesh_upper_group526_part03
import Definitions.hex_3b.hex_76.Def_dusart_mesh_upper_group526_part04
import Definitions.hex_71.hex_e2.Def_dusart_mesh_upper_group526_part05
import Definitions.hex_31.hex_c6.Def_dusart_mesh_upper_group526_part06
import Definitions.hex_94.hex_c8.Def_dusart_mesh_upper_group526_part07
import Definitions.hex_f2.hex_41.Def_dusart_mesh_upper_group526_part08
import Definitions.hex_98.hex_95.Def_dusart_mesh_upper_group526_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g526 : DusartNumeric.GenericSpec 7213539584 7230316800 7213455633026764 7230229888205305 := by
 intro S step compose
 exact (compose (g526_part0 S step @compose) (compose (g526_part1 S step @compose) (compose (g526_part2 S step @compose) (compose (g526_part3 S step @compose) (compose (g526_part4 S step @compose) (compose (g526_part5 S step @compose) (compose (g526_part6 S step @compose) (compose (g526_part7 S step @compose) (compose (g526_part8 S step @compose) (g526_part9 S step @compose))))))))))
end DusartFinitePlain


