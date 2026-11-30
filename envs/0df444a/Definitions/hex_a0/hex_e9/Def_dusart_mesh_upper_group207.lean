-- Prove2me | Definitions.hex_a0.hex_e9.Def_dusart_mesh_upper_group207
-- name    : dusart_mesh_upper_group207
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:02:39.700636+00:00
-- url     : https://prove2.me/theorems/a0e97a0d-b2b5-4136-b997-6298dd36f3b6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d2.hex_49.Def_dusart_mesh_upper_group207_part00
import Definitions.hex_fb.hex_9f.Def_dusart_mesh_upper_group207_part01
import Definitions.hex_87.hex_1e.Def_dusart_mesh_upper_group207_part02
import Definitions.hex_77.hex_63.Def_dusart_mesh_upper_group207_part03
import Definitions.hex_4c.hex_fc.Def_dusart_mesh_upper_group207_part04
import Definitions.hex_7b.hex_34.Def_dusart_mesh_upper_group207_part05
import Definitions.hex_4c.hex_53.Def_dusart_mesh_upper_group207_part06
import Definitions.hex_89.hex_a5.Def_dusart_mesh_upper_group207_part07
import Definitions.hex_bb.hex_93.Def_dusart_mesh_upper_group207_part08
import Definitions.hex_17.hex_0b.Def_dusart_mesh_upper_group207_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g207 : DusartNumeric.GenericSpec 1861607680 1878384896 1861568408677568 1878340209755926 := by
 intro S step compose
 exact (compose (g207_part0 S step @compose) (compose (g207_part1 S step @compose) (compose (g207_part2 S step @compose) (compose (g207_part3 S step @compose) (compose (g207_part4 S step @compose) (compose (g207_part5 S step @compose) (compose (g207_part6 S step @compose) (compose (g207_part7 S step @compose) (compose (g207_part8 S step @compose) (g207_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g207


