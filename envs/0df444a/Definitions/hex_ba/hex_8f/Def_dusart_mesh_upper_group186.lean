-- Prove2me | Definitions.hex_ba.hex_8f.Def_dusart_mesh_upper_group186
-- name    : dusart_mesh_upper_group186
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:59:52.43308+00:00
-- url     : https://prove2.me/theorems/ba8f814c-9e68-4202-acdd-495487b59956
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_c8.hex_66.Def_dusart_mesh_upper_group186_part00
import Definitions.hex_80.hex_bc.Def_dusart_mesh_upper_group186_part01
import Definitions.hex_ab.hex_fd.Def_dusart_mesh_upper_group186_part02
import Definitions.hex_8a.hex_7a.Def_dusart_mesh_upper_group186_part03
import Definitions.hex_59.hex_ed.Def_dusart_mesh_upper_group186_part04
import Definitions.hex_97.hex_6d.Def_dusart_mesh_upper_group186_part05
import Definitions.hex_58.hex_b3.Def_dusart_mesh_upper_group186_part06
import Definitions.hex_b3.hex_f1.Def_dusart_mesh_upper_group186_part07
import Definitions.hex_08.hex_04.Def_dusart_mesh_upper_group186_part08
import Definitions.hex_5b.hex_e5.Def_dusart_mesh_upper_group186_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g186 : DusartNumeric.GenericSpec 1509286144 1526063360 1509264249391272 1526034985195101 := by
 intro S step compose
 exact (compose (g186_part0 S step @compose) (compose (g186_part1 S step @compose) (compose (g186_part2 S step @compose) (compose (g186_part3 S step @compose) (compose (g186_part4 S step @compose) (compose (g186_part5 S step @compose) (compose (g186_part6 S step @compose) (compose (g186_part7 S step @compose) (compose (g186_part8 S step @compose) (g186_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g186


