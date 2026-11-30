-- Prove2me | Definitions.hex_7e.hex_f2.Def_dusart_mesh_upper_group208
-- name    : dusart_mesh_upper_group208
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:35.953591+00:00
-- url     : https://prove2.me/theorems/7ef2f397-396f-45f2-9302-a953a79c264a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ad.hex_b5.Def_dusart_mesh_upper_group208_part00
import Definitions.hex_b4.hex_35.Def_dusart_mesh_upper_group208_part01
import Definitions.hex_d9.hex_f0.Def_dusart_mesh_upper_group208_part02
import Definitions.hex_43.hex_a8.Def_dusart_mesh_upper_group208_part03
import Definitions.hex_04.hex_4a.Def_dusart_mesh_upper_group208_part04
import Definitions.hex_20.hex_69.Def_dusart_mesh_upper_group208_part05
import Definitions.hex_4e.hex_23.Def_dusart_mesh_upper_group208_part06
import Definitions.hex_8f.hex_77.Def_dusart_mesh_upper_group208_part07
import Definitions.hex_67.hex_07.Def_dusart_mesh_upper_group208_part08
import Definitions.hex_84.hex_31.Def_dusart_mesh_upper_group208_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g208 : DusartNumeric.GenericSpec 1878384896 1895162112 1878340209755926 1895112577348767 := by
 intro S step compose
 exact (compose (g208_part0 S step @compose) (compose (g208_part1 S step @compose) (compose (g208_part2 S step @compose) (compose (g208_part3 S step @compose) (compose (g208_part4 S step @compose) (compose (g208_part5 S step @compose) (compose (g208_part6 S step @compose) (compose (g208_part7 S step @compose) (compose (g208_part8 S step @compose) (g208_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g208


