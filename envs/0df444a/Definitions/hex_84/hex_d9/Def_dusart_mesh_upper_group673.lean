-- Prove2me | Definitions.hex_84.hex_d9.Def_dusart_mesh_upper_group673
-- name    : dusart_mesh_upper_group673
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:16:48.055885+00:00
-- url     : https://prove2.me/theorems/84d9a036-1bc7-437c-b863-ab88406711e1
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8d.hex_f6.Def_dusart_mesh_upper_group673_part00
import Definitions.hex_9d.hex_3e.Def_dusart_mesh_upper_group673_part01
import Definitions.hex_92.hex_bc.Def_dusart_mesh_upper_group673_part02
import Definitions.hex_c8.hex_23.Def_dusart_mesh_upper_group673_part03
import Definitions.hex_a7.hex_f6.Def_dusart_mesh_upper_group673_part04
import Definitions.hex_35.hex_c6.Def_dusart_mesh_upper_group673_part05
import Definitions.hex_93.hex_f0.Def_dusart_mesh_upper_group673_part06
import Definitions.hex_a6.hex_02.Def_dusart_mesh_upper_group673_part07
import Definitions.hex_36.hex_ff.Def_dusart_mesh_upper_group673_part08
import Definitions.hex_a8.hex_dd.Def_dusart_mesh_upper_group673_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g673 : DusartNumeric.GenericSpec 9679790336 9696567552 9679723531427076 9696503881362997 := by
 intro S step compose
 exact (compose (g673_part0 S step @compose) (compose (g673_part1 S step @compose) (compose (g673_part2 S step @compose) (compose (g673_part3 S step @compose) (compose (g673_part4 S step @compose) (compose (g673_part5 S step @compose) (compose (g673_part6 S step @compose) (compose (g673_part7 S step @compose) (compose (g673_part8 S step @compose) (g673_part9 S step @compose))))))))))
end DusartFinitePlain


