-- Prove2me | Definitions.hex_f6.hex_10.Def_dusart_mesh_upper_group516
-- name    : dusart_mesh_upper_group516
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:59:27.972978+00:00
-- url     : https://prove2.me/theorems/f6101ea4-9593-4bfd-854c-fd6fb4fc3d3c
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_10.hex_2f.Def_dusart_mesh_upper_group516_part00
import Definitions.hex_6b.hex_75.Def_dusart_mesh_upper_group516_part01
import Definitions.hex_dd.hex_f8.Def_dusart_mesh_upper_group516_part02
import Definitions.hex_bc.hex_b7.Def_dusart_mesh_upper_group516_part03
import Definitions.hex_c4.hex_7a.Def_dusart_mesh_upper_group516_part04
import Definitions.hex_19.hex_b7.Def_dusart_mesh_upper_group516_part05
import Definitions.hex_d6.hex_e1.Def_dusart_mesh_upper_group516_part06
import Definitions.hex_d8.hex_42.Def_dusart_mesh_upper_group516_part07
import Definitions.hex_96.hex_3e.Def_dusart_mesh_upper_group516_part08
import Definitions.hex_ab.hex_a5.Def_dusart_mesh_upper_group516_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g516 : DusartNumeric.GenericSpec 7045767424 7062544640 7045692369120385 7062492341983022 := by
 intro S step compose
 exact (compose (g516_part0 S step @compose) (compose (g516_part1 S step @compose) (compose (g516_part2 S step @compose) (compose (g516_part3 S step @compose) (compose (g516_part4 S step @compose) (compose (g516_part5 S step @compose) (compose (g516_part6 S step @compose) (compose (g516_part7 S step @compose) (compose (g516_part8 S step @compose) (g516_part9 S step @compose))))))))))
end DusartFinitePlain


