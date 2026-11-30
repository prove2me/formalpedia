-- Prove2me | Definitions.hex_ce.hex_5a.Def_dusart_mesh_upper_group625
-- name    : dusart_mesh_upper_group625
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:04:13.090284+00:00
-- url     : https://prove2.me/theorems/ce5a6ec9-3d27-485d-9808-f1f901293619
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ae.hex_1b.Def_dusart_mesh_upper_group625_part00
import Definitions.hex_0c.hex_0e.Def_dusart_mesh_upper_group625_part01
import Definitions.hex_4f.hex_17.Def_dusart_mesh_upper_group625_part02
import Definitions.hex_b1.hex_15.Def_dusart_mesh_upper_group625_part03
import Definitions.hex_9b.hex_ac.Def_dusart_mesh_upper_group625_part04
import Definitions.hex_55.hex_eb.Def_dusart_mesh_upper_group625_part05
import Definitions.hex_d6.hex_86.Def_dusart_mesh_upper_group625_part06
import Definitions.hex_79.hex_96.Def_dusart_mesh_upper_group625_part07
import Definitions.hex_83.hex_7d.Def_dusart_mesh_upper_group625_part08
import Definitions.hex_c5.hex_95.Def_dusart_mesh_upper_group625_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g625 : DusartNumeric.GenericSpec 8874483968 8891261184 8874400845369826 8891174447209440 := by
 intro S step compose
 exact (compose (g625_part0 S step @compose) (compose (g625_part1 S step @compose) (compose (g625_part2 S step @compose) (compose (g625_part3 S step @compose) (compose (g625_part4 S step @compose) (compose (g625_part5 S step @compose) (compose (g625_part6 S step @compose) (compose (g625_part7 S step @compose) (compose (g625_part8 S step @compose) (g625_part9 S step @compose))))))))))
end DusartFinitePlain


