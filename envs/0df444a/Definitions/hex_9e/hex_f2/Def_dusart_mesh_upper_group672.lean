-- Prove2me | Definitions.hex_9e.hex_f2.Def_dusart_mesh_upper_group672
-- name    : dusart_mesh_upper_group672
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:17:13.878982+00:00
-- url     : https://prove2.me/theorems/9ef26f3b-3dd0-4b71-80f3-4db3e48c839e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0b.hex_29.Def_dusart_mesh_upper_group672_part00
import Definitions.hex_f2.hex_14.Def_dusart_mesh_upper_group672_part01
import Definitions.hex_b8.hex_f8.Def_dusart_mesh_upper_group672_part02
import Definitions.hex_af.hex_e4.Def_dusart_mesh_upper_group672_part03
import Definitions.hex_19.hex_57.Def_dusart_mesh_upper_group672_part04
import Definitions.hex_4d.hex_90.Def_dusart_mesh_upper_group672_part05
import Definitions.hex_53.hex_ae.Def_dusart_mesh_upper_group672_part06
import Definitions.hex_8a.hex_02.Def_dusart_mesh_upper_group672_part07
import Definitions.hex_6b.hex_e8.Def_dusart_mesh_upper_group672_part08
import Definitions.hex_d9.hex_4d.Def_dusart_mesh_upper_group672_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g672 : DusartNumeric.GenericSpec 9663013120 9679790336 9662936651771238 9679723531427076 := by
 intro S step compose
 exact (compose (g672_part0 S step @compose) (compose (g672_part1 S step @compose) (compose (g672_part2 S step @compose) (compose (g672_part3 S step @compose) (compose (g672_part4 S step @compose) (compose (g672_part5 S step @compose) (compose (g672_part6 S step @compose) (compose (g672_part7 S step @compose) (compose (g672_part8 S step @compose) (g672_part9 S step @compose))))))))))
end DusartFinitePlain


