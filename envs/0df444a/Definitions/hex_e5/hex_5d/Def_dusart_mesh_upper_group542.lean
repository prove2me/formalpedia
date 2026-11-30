-- Prove2me | Definitions.hex_e5.hex_5d.Def_dusart_mesh_upper_group542
-- name    : dusart_mesh_upper_group542
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:45.735032+00:00
-- url     : https://prove2.me/theorems/e55dde84-eec6-447f-8059-b0855d707d3a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a5.hex_d2.Def_dusart_mesh_upper_group542_part00
import Definitions.hex_71.hex_7e.Def_dusart_mesh_upper_group542_part01
import Definitions.hex_bc.hex_cd.Def_dusart_mesh_upper_group542_part02
import Definitions.hex_f2.hex_a9.Def_dusart_mesh_upper_group542_part03
import Definitions.hex_62.hex_94.Def_dusart_mesh_upper_group542_part04
import Definitions.hex_8d.hex_33.Def_dusart_mesh_upper_group542_part05
import Definitions.hex_06.hex_ce.Def_dusart_mesh_upper_group542_part06
import Definitions.hex_fc.hex_ed.Def_dusart_mesh_upper_group542_part07
import Definitions.hex_fc.hex_57.Def_dusart_mesh_upper_group542_part08
import Definitions.hex_5b.hex_08.Def_dusart_mesh_upper_group542_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g542 : DusartNumeric.GenericSpec 7481975040 7498752256 7481892140071271 7498677379087803 := by
 intro S step compose
 exact (compose (g542_part0 S step @compose) (compose (g542_part1 S step @compose) (compose (g542_part2 S step @compose) (compose (g542_part3 S step @compose) (compose (g542_part4 S step @compose) (compose (g542_part5 S step @compose) (compose (g542_part6 S step @compose) (compose (g542_part7 S step @compose) (compose (g542_part8 S step @compose) (g542_part9 S step @compose))))))))))
end DusartFinitePlain


