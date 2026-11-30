-- Prove2me | Definitions.hex_ad.hex_3c.Def_dusart_mesh_upper_group567
-- name    : dusart_mesh_upper_group567
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:58:36.786783+00:00
-- url     : https://prove2.me/theorems/ad3c3090-c519-4bc1-b63a-783bf7bbc5c6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0e.hex_1f.Def_dusart_mesh_upper_group567_part00
import Definitions.hex_c8.hex_dd.Def_dusart_mesh_upper_group567_part01
import Definitions.hex_fa.hex_e7.Def_dusart_mesh_upper_group567_part02
import Definitions.hex_a0.hex_e9.Def_dusart_mesh_upper_group567_part03
import Definitions.hex_21.hex_a3.Def_dusart_mesh_upper_group567_part04
import Definitions.hex_cf.hex_60.Def_dusart_mesh_upper_group567_part05
import Definitions.hex_dc.hex_1e.Def_dusart_mesh_upper_group567_part06
import Definitions.hex_ea.hex_64.Def_dusart_mesh_upper_group567_part07
import Definitions.hex_40.hex_c5.Def_dusart_mesh_upper_group567_part08
import Definitions.hex_3d.hex_0c.Def_dusart_mesh_upper_group567_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g567 : DusartNumeric.GenericSpec 7901405440 7918182656 7901279936113055 7918066696337914 := by
 intro S step compose
 exact (compose (g567_part0 S step @compose) (compose (g567_part1 S step @compose) (compose (g567_part2 S step @compose) (compose (g567_part3 S step @compose) (compose (g567_part4 S step @compose) (compose (g567_part5 S step @compose) (compose (g567_part6 S step @compose) (compose (g567_part7 S step @compose) (compose (g567_part8 S step @compose) (g567_part9 S step @compose))))))))))
end DusartFinitePlain


