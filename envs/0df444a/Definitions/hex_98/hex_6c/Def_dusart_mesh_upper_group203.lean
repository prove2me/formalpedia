-- Prove2me | Definitions.hex_98.hex_6c.Def_dusart_mesh_upper_group203
-- name    : dusart_mesh_upper_group203
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:03:24.32297+00:00
-- url     : https://prove2.me/theorems/986c9e34-a642-4027-872b-924385fca461
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_e6.hex_2a.Def_dusart_mesh_upper_group203_part00
import Definitions.hex_cc.hex_f5.Def_dusart_mesh_upper_group203_part01
import Definitions.hex_e6.hex_5b.Def_dusart_mesh_upper_group203_part02
import Definitions.hex_4c.hex_20.Def_dusart_mesh_upper_group203_part03
import Definitions.hex_2a.hex_47.Def_dusart_mesh_upper_group203_part04
import Definitions.hex_c0.hex_98.Def_dusart_mesh_upper_group203_part05
import Definitions.hex_ac.hex_60.Def_dusart_mesh_upper_group203_part06
import Definitions.hex_12.hex_5d.Def_dusart_mesh_upper_group203_part07
import Definitions.hex_f0.hex_96.Def_dusart_mesh_upper_group203_part08
import Definitions.hex_80.hex_c7.Def_dusart_mesh_upper_group203_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g203 : DusartNumeric.GenericSpec 1794498816 1811276032 1794465260341457 1811247136805645 := by
 intro S step compose
 exact (compose (g203_part0 S step @compose) (compose (g203_part1 S step @compose) (compose (g203_part2 S step @compose) (compose (g203_part3 S step @compose) (compose (g203_part4 S step @compose) (compose (g203_part5 S step @compose) (compose (g203_part6 S step @compose) (compose (g203_part7 S step @compose) (compose (g203_part8 S step @compose) (g203_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g203


