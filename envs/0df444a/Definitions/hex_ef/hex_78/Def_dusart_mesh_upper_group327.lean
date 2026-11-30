-- Prove2me | Definitions.hex_ef.hex_78.Def_dusart_mesh_upper_group327
-- name    : dusart_mesh_upper_group327
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:26:36.077748+00:00
-- url     : https://prove2.me/theorems/ef78f247-0677-42ee-b214-00a166bbaf5e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_4d.hex_9d.Def_dusart_mesh_upper_group327_part00
import Definitions.hex_a5.hex_04.Def_dusart_mesh_upper_group327_part01
import Definitions.hex_c6.hex_5c.Def_dusart_mesh_upper_group327_part02
import Definitions.hex_48.hex_98.Def_dusart_mesh_upper_group327_part03
import Definitions.hex_ef.hex_f9.Def_dusart_mesh_upper_group327_part04
import Definitions.hex_ba.hex_6f.Def_dusart_mesh_upper_group327_part05
import Definitions.hex_46.hex_2f.Def_dusart_mesh_upper_group327_part06
import Definitions.hex_69.hex_8c.Def_dusart_mesh_upper_group327_part07
import Definitions.hex_e4.hex_ed.Def_dusart_mesh_upper_group327_part08
import Definitions.hex_34.hex_07.Def_dusart_mesh_upper_group327_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g327 : DusartNumeric.GenericSpec 3874873600 3891650816 3874836111319544 3891616546094104 := by
 intro S step compose
 exact (compose (g327_part0 S step @compose) (compose (g327_part1 S step @compose) (compose (g327_part2 S step @compose) (compose (g327_part3 S step @compose) (compose (g327_part4 S step @compose) (compose (g327_part5 S step @compose) (compose (g327_part6 S step @compose) (compose (g327_part7 S step @compose) (compose (g327_part8 S step @compose) (g327_part9 S step @compose))))))))))
end DusartFinitePlain


