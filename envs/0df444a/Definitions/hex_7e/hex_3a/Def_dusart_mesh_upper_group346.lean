-- Prove2me | Definitions.hex_7e.hex_3a.Def_dusart_mesh_upper_group346
-- name    : dusart_mesh_upper_group346
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:33:00.219797+00:00
-- url     : https://prove2.me/theorems/7e3a14bf-3630-4f54-aaad-a9c76e6417f6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_72.hex_53.Def_dusart_mesh_upper_group346_part00
import Definitions.hex_0c.hex_70.Def_dusart_mesh_upper_group346_part01
import Definitions.hex_9f.hex_c1.Def_dusart_mesh_upper_group346_part02
import Definitions.hex_08.hex_9b.Def_dusart_mesh_upper_group346_part03
import Definitions.hex_e1.hex_85.Def_dusart_mesh_upper_group346_part04
import Definitions.hex_b8.hex_c0.Def_dusart_mesh_upper_group346_part05
import Definitions.hex_24.hex_bc.Def_dusart_mesh_upper_group346_part06
import Definitions.hex_87.hex_d0.Def_dusart_mesh_upper_group346_part07
import Definitions.hex_9a.hex_4f.Def_dusart_mesh_upper_group346_part08
import Definitions.hex_2a.hex_ee.Def_dusart_mesh_upper_group346_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g346 : DusartNumeric.GenericSpec 4193640704 4210417920 4193556514416307 4210349551583667 := by
 intro S step compose
 exact (compose (g346_part0 S step @compose) (compose (g346_part1 S step @compose) (compose (g346_part2 S step @compose) (compose (g346_part3 S step @compose) (compose (g346_part4 S step @compose) (compose (g346_part5 S step @compose) (compose (g346_part6 S step @compose) (compose (g346_part7 S step @compose) (compose (g346_part8 S step @compose) (g346_part9 S step @compose))))))))))
end DusartFinitePlain


