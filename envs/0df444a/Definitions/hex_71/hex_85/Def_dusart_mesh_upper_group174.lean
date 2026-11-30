-- Prove2me | Definitions.hex_71.hex_85.Def_dusart_mesh_upper_group174
-- name    : dusart_mesh_upper_group174
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:59:46.331418+00:00
-- url     : https://prove2.me/theorems/718519e0-3bbe-45d2-bee4-5e81cdc4708f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ad.hex_ce.Def_dusart_mesh_upper_group174_part00
import Definitions.hex_1d.hex_3b.Def_dusart_mesh_upper_group174_part01
import Definitions.hex_d3.hex_7b.Def_dusart_mesh_upper_group174_part02
import Definitions.hex_ae.hex_c3.Def_dusart_mesh_upper_group174_part03
import Definitions.hex_83.hex_54.Def_dusart_mesh_upper_group174_part04
import Definitions.hex_5f.hex_6d.Def_dusart_mesh_upper_group174_part05
import Definitions.hex_00.hex_26.Def_dusart_mesh_upper_group174_part06
import Definitions.hex_dc.hex_a4.Def_dusart_mesh_upper_group174_part07
import Definitions.hex_1c.hex_21.Def_dusart_mesh_upper_group174_part08
import Definitions.hex_e4.hex_97.Def_dusart_mesh_upper_group174_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g174 : DusartNumeric.GenericSpec 1307959552 1324736768 1307919231119769 1324692615871163 := by
 intro S step compose
 exact (compose (g174_part0 S step @compose) (compose (g174_part1 S step @compose) (compose (g174_part2 S step @compose) (compose (g174_part3 S step @compose) (compose (g174_part4 S step @compose) (compose (g174_part5 S step @compose) (compose (g174_part6 S step @compose) (compose (g174_part7 S step @compose) (compose (g174_part8 S step @compose) (g174_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g174


