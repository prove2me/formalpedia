-- Prove2me | Definitions.hex_86.hex_05.Def_dusart_mesh_upper_group415
-- name    : dusart_mesh_upper_group415
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:42:32.670153+00:00
-- url     : https://prove2.me/theorems/8605fe9e-50e0-490d-83ee-80d9fce4c26d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_7e.hex_ed.Def_dusart_mesh_upper_group415_part00
import Definitions.hex_96.hex_c0.Def_dusart_mesh_upper_group415_part01
import Definitions.hex_4b.hex_af.Def_dusart_mesh_upper_group415_part02
import Definitions.hex_91.hex_a3.Def_dusart_mesh_upper_group415_part03
import Definitions.hex_60.hex_a6.Def_dusart_mesh_upper_group415_part04
import Definitions.hex_46.hex_a6.Def_dusart_mesh_upper_group415_part05
import Definitions.hex_fb.hex_76.Def_dusart_mesh_upper_group415_part06
import Definitions.hex_c1.hex_cf.Def_dusart_mesh_upper_group415_part07
import Definitions.hex_07.hex_5e.Def_dusart_mesh_upper_group415_part08
import Definitions.hex_02.hex_a4.Def_dusart_mesh_upper_group415_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g415 : DusartNumeric.GenericSpec 5351268608 5368045824 5351192999739227 5367972142094645 := by
 intro S step compose
 exact (compose (g415_part0 S step @compose) (compose (g415_part1 S step @compose) (compose (g415_part2 S step @compose) (compose (g415_part3 S step @compose) (compose (g415_part4 S step @compose) (compose (g415_part5 S step @compose) (compose (g415_part6 S step @compose) (compose (g415_part7 S step @compose) (compose (g415_part8 S step @compose) (g415_part9 S step @compose))))))))))
end DusartFinitePlain


