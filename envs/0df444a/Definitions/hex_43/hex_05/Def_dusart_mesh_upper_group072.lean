-- Prove2me | Definitions.hex_43.hex_05.Def_dusart_mesh_upper_group072
-- name    : dusart_mesh_upper_group072
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:53:20.119959+00:00
-- url     : https://prove2.me/theorems/43053777-64fe-4cfa-93e7-8002d2b49fbb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_0c.hex_cf.Def_dusart_mesh_upper_group072_part00
import Definitions.hex_1c.hex_1a.Def_dusart_mesh_upper_group072_part01
import Definitions.hex_67.hex_80.Def_dusart_mesh_upper_group072_part02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g72 : DusartNumeric.GenericSpec 301326592 305520896 301312452401436 305503987964008 := by
 intro S step compose
 exact (compose (g72_part0 S step @compose) (compose (g72_part1 S step @compose) (g72_part2 S step @compose)))
end DusartFinitePlain
#print axioms DusartFinitePlain.g72


