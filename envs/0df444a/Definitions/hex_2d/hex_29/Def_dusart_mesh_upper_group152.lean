-- Prove2me | Definitions.hex_2d.hex_29.Def_dusart_mesh_upper_group152
-- name    : dusart_mesh_upper_group152
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:57.629437+00:00
-- url     : https://prove2.me/theorems/2d29db56-cda5-4087-abc5-df42d5433e82
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_65.hex_7b.Def_dusart_mesh_upper_group152_part00
import Definitions.hex_38.hex_9c.Def_dusart_mesh_upper_group152_part01
import Definitions.hex_12.hex_f4.Def_dusart_mesh_upper_group152_part02
import Definitions.hex_c3.hex_27.Def_dusart_mesh_upper_group152_part03
import Definitions.hex_ba.hex_50.Def_dusart_mesh_upper_group152_part04
import Definitions.hex_4e.hex_ab.Def_dusart_mesh_upper_group152_part05
import Definitions.hex_2f.hex_39.Def_dusart_mesh_upper_group152_part06
import Definitions.hex_4a.hex_4e.Def_dusart_mesh_upper_group152_part07
import Definitions.hex_2b.hex_59.Def_dusart_mesh_upper_group152_part08
import Definitions.hex_46.hex_ed.Def_dusart_mesh_upper_group152_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g152 : DusartNumeric.GenericSpec 938860800 955638016 938827934867994 955604281400543 := by
 intro S step compose
 exact (compose (g152_part0 S step @compose) (compose (g152_part1 S step @compose) (compose (g152_part2 S step @compose) (compose (g152_part3 S step @compose) (compose (g152_part4 S step @compose) (compose (g152_part5 S step @compose) (compose (g152_part6 S step @compose) (compose (g152_part7 S step @compose) (compose (g152_part8 S step @compose) (g152_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g152


