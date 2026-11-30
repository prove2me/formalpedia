-- Prove2me | Definitions.hex_a3.hex_1a.Def_dusart_mesh_upper_group206
-- name    : dusart_mesh_upper_group206
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:01:50.300983+00:00
-- url     : https://prove2.me/theorems/a31a7875-00f5-4084-b220-d580afac6eeb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0d.hex_70.Def_dusart_mesh_upper_group206_part00
import Definitions.hex_17.hex_e1.Def_dusart_mesh_upper_group206_part01
import Definitions.hex_c2.hex_21.Def_dusart_mesh_upper_group206_part02
import Definitions.hex_87.hex_46.Def_dusart_mesh_upper_group206_part03
import Definitions.hex_59.hex_69.Def_dusart_mesh_upper_group206_part04
import Definitions.hex_3b.hex_5e.Def_dusart_mesh_upper_group206_part05
import Definitions.hex_3c.hex_a2.Def_dusart_mesh_upper_group206_part06
import Definitions.hex_0b.hex_7d.Def_dusart_mesh_upper_group206_part07
import Definitions.hex_7e.hex_04.Def_dusart_mesh_upper_group206_part08
import Definitions.hex_34.hex_d4.Def_dusart_mesh_upper_group206_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g206 : DusartNumeric.GenericSpec 1844830464 1861607680 1844796218600763 1861568408677568 := by
 intro S step compose
 exact (compose (g206_part0 S step @compose) (compose (g206_part1 S step @compose) (compose (g206_part2 S step @compose) (compose (g206_part3 S step @compose) (compose (g206_part4 S step @compose) (compose (g206_part5 S step @compose) (compose (g206_part6 S step @compose) (compose (g206_part7 S step @compose) (compose (g206_part8 S step @compose) (g206_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g206


