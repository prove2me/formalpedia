-- Prove2me | Definitions.hex_f9.hex_df.Def_dusart_mesh_upper_group367
-- name    : dusart_mesh_upper_group367
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:34:51.967999+00:00
-- url     : https://prove2.me/theorems/f9df9827-deec-4e12-af6c-8a793656f0b5
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d9.hex_74.Def_dusart_mesh_upper_group367_part00
import Definitions.hex_2e.hex_60.Def_dusart_mesh_upper_group367_part01
import Definitions.hex_82.hex_ef.Def_dusart_mesh_upper_group367_part02
import Definitions.hex_3a.hex_9f.Def_dusart_mesh_upper_group367_part03
import Definitions.hex_01.hex_10.Def_dusart_mesh_upper_group367_part04
import Definitions.hex_86.hex_86.Def_dusart_mesh_upper_group367_part05
import Definitions.hex_ce.hex_4a.Def_dusart_mesh_upper_group367_part06
import Definitions.hex_a4.hex_76.Def_dusart_mesh_upper_group367_part07
import Definitions.hex_26.hex_47.Def_dusart_mesh_upper_group367_part08
import Definitions.hex_a2.hex_76.Def_dusart_mesh_upper_group367_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g367 : DusartNumeric.GenericSpec 4545962240 4562739456 4545896026981128 4562674648614151 := by
 intro S step compose
 exact (compose (g367_part0 S step @compose) (compose (g367_part1 S step @compose) (compose (g367_part2 S step @compose) (compose (g367_part3 S step @compose) (compose (g367_part4 S step @compose) (compose (g367_part5 S step @compose) (compose (g367_part6 S step @compose) (compose (g367_part7 S step @compose) (compose (g367_part8 S step @compose) (g367_part9 S step @compose))))))))))
end DusartFinitePlain


