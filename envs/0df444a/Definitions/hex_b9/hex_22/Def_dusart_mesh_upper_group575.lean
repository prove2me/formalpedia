-- Prove2me | Definitions.hex_b9.hex_22.Def_dusart_mesh_upper_group575
-- name    : dusart_mesh_upper_group575
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:02:02.920378+00:00
-- url     : https://prove2.me/theorems/b922e921-bd27-459b-8066-194674e4c5f5
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_02.hex_fa.Def_dusart_mesh_upper_group575_part00
import Definitions.hex_7b.hex_3f.Def_dusart_mesh_upper_group575_part01
import Definitions.hex_85.hex_0b.Def_dusart_mesh_upper_group575_part02
import Definitions.hex_98.hex_a9.Def_dusart_mesh_upper_group575_part03
import Definitions.hex_c2.hex_7a.Def_dusart_mesh_upper_group575_part04
import Definitions.hex_af.hex_ff.Def_dusart_mesh_upper_group575_part05
import Definitions.hex_4d.hex_a4.Def_dusart_mesh_upper_group575_part06
import Definitions.hex_dd.hex_41.Def_dusart_mesh_upper_group575_part07
import Definitions.hex_55.hex_4e.Def_dusart_mesh_upper_group575_part08
import Definitions.hex_20.hex_41.Def_dusart_mesh_upper_group575_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g575 : DusartNumeric.GenericSpec 8035623168 8052400384 8035530577484113 8052306946255057 := by
 intro S step compose
 exact (compose (g575_part0 S step @compose) (compose (g575_part1 S step @compose) (compose (g575_part2 S step @compose) (compose (g575_part3 S step @compose) (compose (g575_part4 S step @compose) (compose (g575_part5 S step @compose) (compose (g575_part6 S step @compose) (compose (g575_part7 S step @compose) (compose (g575_part8 S step @compose) (g575_part9 S step @compose))))))))))
end DusartFinitePlain


