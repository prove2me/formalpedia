-- Prove2me | Definitions.hex_ad.hex_18.Def_dusart_mesh_upper_group508
-- name    : dusart_mesh_upper_group508
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:54:02.125979+00:00
-- url     : https://prove2.me/theorems/ad187f4e-bb5f-4532-a417-ce68bd5a9816
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_8a.hex_7d.Def_dusart_mesh_upper_group508_part00
import Definitions.hex_e0.hex_24.Def_dusart_mesh_upper_group508_part01
import Definitions.hex_c5.hex_90.Def_dusart_mesh_upper_group508_part02
import Definitions.hex_47.hex_9f.Def_dusart_mesh_upper_group508_part03
import Definitions.hex_ae.hex_98.Def_dusart_mesh_upper_group508_part04
import Definitions.hex_f7.hex_9e.Def_dusart_mesh_upper_group508_part05
import Definitions.hex_db.hex_28.Def_dusart_mesh_upper_group508_part06
import Definitions.hex_01.hex_68.Def_dusart_mesh_upper_group508_part07
import Definitions.hex_65.hex_1b.Def_dusart_mesh_upper_group508_part08
import Definitions.hex_77.hex_9b.Def_dusart_mesh_upper_group508_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g508 : DusartNumeric.GenericSpec 6911549696 6928326912 6911488435812073 6928250907563637 := by
 intro S step compose
 exact (compose (g508_part0 S step @compose) (compose (g508_part1 S step @compose) (compose (g508_part2 S step @compose) (compose (g508_part3 S step @compose) (compose (g508_part4 S step @compose) (compose (g508_part5 S step @compose) (compose (g508_part6 S step @compose) (compose (g508_part7 S step @compose) (compose (g508_part8 S step @compose) (g508_part9 S step @compose))))))))))
end DusartFinitePlain


