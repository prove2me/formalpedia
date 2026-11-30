-- Prove2me | Definitions.hex_06.hex_27.Def_dusart_mesh_upper_group630
-- name    : dusart_mesh_upper_group630
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:04:13.673906+00:00
-- url     : https://prove2.me/theorems/0627c758-a6dc-499b-a097-762bb06173e2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_95.hex_71.Def_dusart_mesh_upper_group630_part00
import Definitions.hex_51.hex_08.Def_dusart_mesh_upper_group630_part01
import Definitions.hex_5a.hex_6b.Def_dusart_mesh_upper_group630_part02
import Definitions.hex_11.hex_cd.Def_dusart_mesh_upper_group630_part03
import Definitions.hex_5a.hex_d2.Def_dusart_mesh_upper_group630_part04
import Definitions.hex_e9.hex_d6.Def_dusart_mesh_upper_group630_part05
import Definitions.hex_b9.hex_40.Def_dusart_mesh_upper_group630_part06
import Definitions.hex_58.hex_90.Def_dusart_mesh_upper_group630_part07
import Definitions.hex_24.hex_ae.Def_dusart_mesh_upper_group630_part08
import Definitions.hex_15.hex_f1.Def_dusart_mesh_upper_group630_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g630 : DusartNumeric.GenericSpec 8958370048 8975147264 8958280149507488 8975048488146620 := by
 intro S step compose
 exact (compose (g630_part0 S step @compose) (compose (g630_part1 S step @compose) (compose (g630_part2 S step @compose) (compose (g630_part3 S step @compose) (compose (g630_part4 S step @compose) (compose (g630_part5 S step @compose) (compose (g630_part6 S step @compose) (compose (g630_part7 S step @compose) (compose (g630_part8 S step @compose) (g630_part9 S step @compose))))))))))
end DusartFinitePlain


