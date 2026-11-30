-- Prove2me | Definitions.hex_32.hex_63.Def_dusart_mesh_upper_group273
-- name    : dusart_mesh_upper_group273
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:08:13.635223+00:00
-- url     : https://prove2.me/theorems/3263cb32-d661-4389-82f5-b12ded7b72f6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d0.hex_04.Def_dusart_mesh_upper_group273_part00
import Definitions.hex_5e.hex_40.Def_dusart_mesh_upper_group273_part01
import Definitions.hex_74.hex_b1.Def_dusart_mesh_upper_group273_part02
import Definitions.hex_64.hex_55.Def_dusart_mesh_upper_group273_part03
import Definitions.hex_e8.hex_28.Def_dusart_mesh_upper_group273_part04
import Definitions.hex_57.hex_f2.Def_dusart_mesh_upper_group273_part05
import Definitions.hex_7c.hex_31.Def_dusart_mesh_upper_group273_part06
import Definitions.hex_26.hex_d6.Def_dusart_mesh_upper_group273_part07
import Definitions.hex_6f.hex_9d.Def_dusart_mesh_upper_group273_part08
import Definitions.hex_ef.hex_ff.Def_dusart_mesh_upper_group273_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g273 : DusartNumeric.GenericSpec 2968903936 2985681152 2968860180781066 2985635550423196 := by
 intro S step compose
 exact (compose (g273_part0 S step @compose) (compose (g273_part1 S step @compose) (compose (g273_part2 S step @compose) (compose (g273_part3 S step @compose) (compose (g273_part4 S step @compose) (compose (g273_part5 S step @compose) (compose (g273_part6 S step @compose) (compose (g273_part7 S step @compose) (compose (g273_part8 S step @compose) (g273_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g273


