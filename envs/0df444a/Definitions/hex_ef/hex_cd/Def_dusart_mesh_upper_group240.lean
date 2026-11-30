-- Prove2me | Definitions.hex_ef.hex_cd.Def_dusart_mesh_upper_group240
-- name    : dusart_mesh_upper_group240
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:03:13.127153+00:00
-- url     : https://prove2.me/theorems/efcd2a15-5ef6-4497-ae49-9d645a0d04bc
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a2.hex_7e.Def_dusart_mesh_upper_group240_part00
import Definitions.hex_75.hex_1a.Def_dusart_mesh_upper_group240_part01
import Definitions.hex_1a.hex_ac.Def_dusart_mesh_upper_group240_part02
import Definitions.hex_c9.hex_ca.Def_dusart_mesh_upper_group240_part03
import Definitions.hex_77.hex_b0.Def_dusart_mesh_upper_group240_part04
import Definitions.hex_66.hex_72.Def_dusart_mesh_upper_group240_part05
import Definitions.hex_0e.hex_4c.Def_dusart_mesh_upper_group240_part06
import Definitions.hex_1a.hex_d0.Def_dusart_mesh_upper_group240_part07
import Definitions.hex_bd.hex_a2.Def_dusart_mesh_upper_group240_part08
import Definitions.hex_5b.hex_e5.Def_dusart_mesh_upper_group240_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g240 : DusartNumeric.GenericSpec 2415255808 2432033024 2415200123007171 2431981220726353 := by
 intro S step compose
 exact (compose (g240_part0 S step @compose) (compose (g240_part1 S step @compose) (compose (g240_part2 S step @compose) (compose (g240_part3 S step @compose) (compose (g240_part4 S step @compose) (compose (g240_part5 S step @compose) (compose (g240_part6 S step @compose) (compose (g240_part7 S step @compose) (compose (g240_part8 S step @compose) (g240_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g240


