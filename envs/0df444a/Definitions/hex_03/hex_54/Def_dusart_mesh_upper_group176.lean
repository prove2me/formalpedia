-- Prove2me | Definitions.hex_03.hex_54.Def_dusart_mesh_upper_group176
-- name    : dusart_mesh_upper_group176
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:59:05.720384+00:00
-- url     : https://prove2.me/theorems/035476b6-c514-4ef0-9c7a-f96778f359bb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_da.hex_21.Def_dusart_mesh_upper_group176_part00
import Definitions.hex_ed.hex_3f.Def_dusart_mesh_upper_group176_part01
import Definitions.hex_d1.hex_00.Def_dusart_mesh_upper_group176_part02
import Definitions.hex_3f.hex_6b.Def_dusart_mesh_upper_group176_part03
import Definitions.hex_35.hex_26.Def_dusart_mesh_upper_group176_part04
import Definitions.hex_90.hex_17.Def_dusart_mesh_upper_group176_part05
import Definitions.hex_a0.hex_68.Def_dusart_mesh_upper_group176_part06
import Definitions.hex_5f.hex_d7.Def_dusart_mesh_upper_group176_part07
import Definitions.hex_10.hex_a3.Def_dusart_mesh_upper_group176_part08
import Definitions.hex_54.hex_99.Def_dusart_mesh_upper_group176_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g176 : DusartNumeric.GenericSpec 1341513984 1358291200 1341477969563958 1358264169415383 := by
 intro S step compose
 exact (compose (g176_part0 S step @compose) (compose (g176_part1 S step @compose) (compose (g176_part2 S step @compose) (compose (g176_part3 S step @compose) (compose (g176_part4 S step @compose) (compose (g176_part5 S step @compose) (compose (g176_part6 S step @compose) (compose (g176_part7 S step @compose) (compose (g176_part8 S step @compose) (g176_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g176


