-- Prove2me | Definitions.hex_4b.hex_43.Def_dusart_mesh_upper_group368
-- name    : dusart_mesh_upper_group368
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:34:57.254007+00:00
-- url     : https://prove2.me/theorems/4b4393ad-eb1d-4c5b-afd4-98e6592bd974
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_00.Def_dusart_mesh_upper_group368_part00
import Definitions.hex_fc.hex_aa.Def_dusart_mesh_upper_group368_part01
import Definitions.hex_19.hex_8d.Def_dusart_mesh_upper_group368_part02
import Definitions.hex_6a.hex_26.Def_dusart_mesh_upper_group368_part03
import Definitions.hex_b8.hex_ed.Def_dusart_mesh_upper_group368_part04
import Definitions.hex_9f.hex_96.Def_dusart_mesh_upper_group368_part05
import Definitions.hex_01.hex_c1.Def_dusart_mesh_upper_group368_part06
import Definitions.hex_29.hex_46.Def_dusart_mesh_upper_group368_part07
import Definitions.hex_ac.hex_0f.Def_dusart_mesh_upper_group368_part08
import Definitions.hex_19.hex_45.Def_dusart_mesh_upper_group368_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g368 : DusartNumeric.GenericSpec 4562739456 4579516672 4562674648614151 4579454175025412 := by
 intro S step compose
 exact (compose (g368_part0 S step @compose) (compose (g368_part1 S step @compose) (compose (g368_part2 S step @compose) (compose (g368_part3 S step @compose) (compose (g368_part4 S step @compose) (compose (g368_part5 S step @compose) (compose (g368_part6 S step @compose) (compose (g368_part7 S step @compose) (compose (g368_part8 S step @compose) (g368_part9 S step @compose))))))))))
end DusartFinitePlain


