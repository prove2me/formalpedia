-- Prove2me | Definitions.hex_cd.hex_16.Def_dusart_mesh_upper_group527
-- name    : dusart_mesh_upper_group527
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:00:23.414986+00:00
-- url     : https://prove2.me/theorems/cd16dae3-463a-49f1-9d21-90c29db27511
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_51.Def_dusart_mesh_upper_group527_part00
import Definitions.hex_9b.hex_5f.Def_dusart_mesh_upper_group527_part01
import Definitions.hex_e2.hex_5e.Def_dusart_mesh_upper_group527_part02
import Definitions.hex_5f.hex_82.Def_dusart_mesh_upper_group527_part03
import Definitions.hex_46.hex_b6.Def_dusart_mesh_upper_group527_part04
import Definitions.hex_fd.hex_01.Def_dusart_mesh_upper_group527_part05
import Definitions.hex_2f.hex_75.Def_dusart_mesh_upper_group527_part06
import Definitions.hex_b7.hex_56.Def_dusart_mesh_upper_group527_part07
import Definitions.hex_93.hex_9b.Def_dusart_mesh_upper_group527_part08
import Definitions.hex_ae.hex_11.Def_dusart_mesh_upper_group527_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g527 : DusartNumeric.GenericSpec 7230316800 7247094016 7230229888205305 7247004178959579 := by
 intro S step compose
 exact (compose (g527_part0 S step @compose) (compose (g527_part1 S step @compose) (compose (g527_part2 S step @compose) (compose (g527_part3 S step @compose) (compose (g527_part4 S step @compose) (compose (g527_part5 S step @compose) (compose (g527_part6 S step @compose) (compose (g527_part7 S step @compose) (compose (g527_part8 S step @compose) (g527_part9 S step @compose))))))))))
end DusartFinitePlain


