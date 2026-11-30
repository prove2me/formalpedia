-- Prove2me | Definitions.hex_ab.hex_82.Def_dusart_mesh_upper_group184
-- name    : dusart_mesh_upper_group184
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:58:27.066296+00:00
-- url     : https://prove2.me/theorems/ab829391-387b-45d7-8dd4-eca37f9b22e3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_52.hex_5f.Def_dusart_mesh_upper_group184_part00
import Definitions.hex_8f.hex_4c.Def_dusart_mesh_upper_group184_part01
import Definitions.hex_67.hex_00.Def_dusart_mesh_upper_group184_part02
import Definitions.hex_b2.hex_dc.Def_dusart_mesh_upper_group184_part03
import Definitions.hex_40.hex_52.Def_dusart_mesh_upper_group184_part04
import Definitions.hex_f7.hex_fc.Def_dusart_mesh_upper_group184_part05
import Definitions.hex_5a.hex_da.Def_dusart_mesh_upper_group184_part06
import Definitions.hex_ea.hex_10.Def_dusart_mesh_upper_group184_part07
import Definitions.hex_e6.hex_2b.Def_dusart_mesh_upper_group184_part08
import Definitions.hex_2e.hex_4d.Def_dusart_mesh_upper_group184_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g184 : DusartNumeric.GenericSpec 1475731712 1492508928 1475688609941587 1492480993565049 := by
 intro S step compose
 exact (compose (g184_part0 S step @compose) (compose (g184_part1 S step @compose) (compose (g184_part2 S step @compose) (compose (g184_part3 S step @compose) (compose (g184_part4 S step @compose) (compose (g184_part5 S step @compose) (compose (g184_part6 S step @compose) (compose (g184_part7 S step @compose) (compose (g184_part8 S step @compose) (g184_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g184


