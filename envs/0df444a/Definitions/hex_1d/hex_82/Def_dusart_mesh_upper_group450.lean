-- Prove2me | Definitions.hex_1d.hex_82.Def_dusart_mesh_upper_group450
-- name    : dusart_mesh_upper_group450
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:47.917117+00:00
-- url     : https://prove2.me/theorems/1d827373-14a6-4465-8ded-555184c5af05
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_96.hex_17.Def_dusart_mesh_upper_group450_part00
import Definitions.hex_fd.hex_71.Def_dusart_mesh_upper_group450_part01
import Definitions.hex_5a.hex_c5.Def_dusart_mesh_upper_group450_part02
import Definitions.hex_1c.hex_c3.Def_dusart_mesh_upper_group450_part03
import Definitions.hex_63.hex_cb.Def_dusart_mesh_upper_group450_part04
import Definitions.hex_3c.hex_11.Def_dusart_mesh_upper_group450_part05
import Definitions.hex_d8.hex_1e.Def_dusart_mesh_upper_group450_part06
import Definitions.hex_32.hex_6a.Def_dusart_mesh_upper_group450_part07
import Definitions.hex_da.hex_ea.Def_dusart_mesh_upper_group450_part08
import Definitions.hex_39.hex_1b.Def_dusart_mesh_upper_group450_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g450 : DusartNumeric.GenericSpec 5938471168 5955248384 5938396590954629 5955164138686701 := by
 intro S step compose
 exact (compose (g450_part0 S step @compose) (compose (g450_part1 S step @compose) (compose (g450_part2 S step @compose) (compose (g450_part3 S step @compose) (compose (g450_part4 S step @compose) (compose (g450_part5 S step @compose) (compose (g450_part6 S step @compose) (compose (g450_part7 S step @compose) (compose (g450_part8 S step @compose) (g450_part9 S step @compose))))))))))
end DusartFinitePlain


