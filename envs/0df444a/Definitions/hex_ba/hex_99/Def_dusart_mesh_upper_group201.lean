-- Prove2me | Definitions.hex_ba.hex_99.Def_dusart_mesh_upper_group201
-- name    : dusart_mesh_upper_group201
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:44.370986+00:00
-- url     : https://prove2.me/theorems/ba993ca5-b730-4e5d-86bb-228e16807000
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ec.hex_90.Def_dusart_mesh_upper_group201_part00
import Definitions.hex_ed.hex_fb.Def_dusart_mesh_upper_group201_part01
import Definitions.hex_59.hex_a4.Def_dusart_mesh_upper_group201_part02
import Definitions.hex_10.hex_53.Def_dusart_mesh_upper_group201_part03
import Definitions.hex_bf.hex_68.Def_dusart_mesh_upper_group201_part04
import Definitions.hex_07.hex_c7.Def_dusart_mesh_upper_group201_part05
import Definitions.hex_67.hex_01.Def_dusart_mesh_upper_group201_part06
import Definitions.hex_56.hex_ca.Def_dusart_mesh_upper_group201_part07
import Definitions.hex_4c.hex_ba.Def_dusart_mesh_upper_group201_part08
import Definitions.hex_55.hex_c4.Def_dusart_mesh_upper_group201_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g201 : DusartNumeric.GenericSpec 1760944384 1777721600 1760909451249530 1777681838997207 := by
 intro S step compose
 exact (compose (g201_part0 S step @compose) (compose (g201_part1 S step @compose) (compose (g201_part2 S step @compose) (compose (g201_part3 S step @compose) (compose (g201_part4 S step @compose) (compose (g201_part5 S step @compose) (compose (g201_part6 S step @compose) (compose (g201_part7 S step @compose) (compose (g201_part8 S step @compose) (g201_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g201


