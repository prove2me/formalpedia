-- Prove2me | Definitions.hex_bd.hex_d7.Def_dusart_mesh_upper_group205
-- name    : dusart_mesh_upper_group205
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:58:12.170379+00:00
-- url     : https://prove2.me/theorems/bdd71028-d4e2-4afd-9213-202c42a54f7f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_4e.Def_dusart_mesh_upper_group205_part00
import Definitions.hex_7a.hex_80.Def_dusart_mesh_upper_group205_part01
import Definitions.hex_9f.hex_50.Def_dusart_mesh_upper_group205_part02
import Definitions.hex_e9.hex_ad.Def_dusart_mesh_upper_group205_part03
import Definitions.hex_56.hex_71.Def_dusart_mesh_upper_group205_part04
import Definitions.hex_e2.hex_79.Def_dusart_mesh_upper_group205_part05
import Definitions.hex_2e.hex_8f.Def_dusart_mesh_upper_group205_part06
import Definitions.hex_fa.hex_d9.Def_dusart_mesh_upper_group205_part07
import Definitions.hex_06.hex_51.Def_dusart_mesh_upper_group205_part08
import Definitions.hex_f6.hex_09.Def_dusart_mesh_upper_group205_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g205 : DusartNumeric.GenericSpec 1828053248 1844830464 1828018271155455 1844796218600763 := by
 intro S step compose
 exact (compose (g205_part0 S step @compose) (compose (g205_part1 S step @compose) (compose (g205_part2 S step @compose) (compose (g205_part3 S step @compose) (compose (g205_part4 S step @compose) (compose (g205_part5 S step @compose) (compose (g205_part6 S step @compose) (compose (g205_part7 S step @compose) (compose (g205_part8 S step @compose) (g205_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g205


