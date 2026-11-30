-- Prove2me | Definitions.hex_6f.hex_7d.Def_dusart_mesh_upper_group120
-- name    : dusart_mesh_upper_group120
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:41.129446+00:00
-- url     : https://prove2.me/theorems/6f7d8bd2-ab87-44a2-9c2e-70eabc7091a2
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f7.hex_80.Def_dusart_mesh_upper_group120_part00
import Definitions.hex_91.hex_49.Def_dusart_mesh_upper_group120_part01
import Definitions.hex_60.hex_49.Def_dusart_mesh_upper_group120_part02
import Definitions.hex_44.hex_68.Def_dusart_mesh_upper_group120_part03
import Definitions.hex_f5.hex_71.Def_dusart_mesh_upper_group120_part04
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g120 : DusartNumeric.GenericSpec 603316480 611705088 603300169918635 611687012565571 := by
 intro S step compose
 exact (compose (g120_part0 S step @compose) (compose (g120_part1 S step @compose) (compose (g120_part2 S step @compose) (compose (g120_part3 S step @compose) (g120_part4 S step @compose)))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g120


