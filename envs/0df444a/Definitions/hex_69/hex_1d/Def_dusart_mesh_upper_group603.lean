-- Prove2me | Definitions.hex_69.hex_1d.Def_dusart_mesh_upper_group603
-- name    : dusart_mesh_upper_group603
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:04:01.442342+00:00
-- url     : https://prove2.me/theorems/691db989-d16e-4e8d-a5e0-f5f0a3c1c5f3
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_fd.hex_69.Def_dusart_mesh_upper_group603_part00
import Definitions.hex_aa.hex_55.Def_dusart_mesh_upper_group603_part01
import Definitions.hex_07.hex_ff.Def_dusart_mesh_upper_group603_part02
import Definitions.hex_f0.hex_49.Def_dusart_mesh_upper_group603_part03
import Definitions.hex_0d.hex_02.Def_dusart_mesh_upper_group603_part04
import Definitions.hex_9a.hex_4f.Def_dusart_mesh_upper_group603_part05
import Definitions.hex_c3.hex_de.Def_dusart_mesh_upper_group603_part06
import Definitions.hex_cb.hex_f5.Def_dusart_mesh_upper_group603_part07
import Definitions.hex_70.hex_44.Def_dusart_mesh_upper_group603_part08
import Definitions.hex_81.hex_dd.Def_dusart_mesh_upper_group603_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g603 : DusartNumeric.GenericSpec 8505385216 8522162432 8505311101991636 8522088084394026 := by
 intro S step compose
 exact (compose (g603_part0 S step @compose) (compose (g603_part1 S step @compose) (compose (g603_part2 S step @compose) (compose (g603_part3 S step @compose) (compose (g603_part4 S step @compose) (compose (g603_part5 S step @compose) (compose (g603_part6 S step @compose) (compose (g603_part7 S step @compose) (compose (g603_part8 S step @compose) (g603_part9 S step @compose))))))))))
end DusartFinitePlain


