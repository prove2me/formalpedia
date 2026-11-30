-- Prove2me | Definitions.hex_09.hex_06.Def_dusart_mesh_upper_group301
-- name    : dusart_mesh_upper_group301
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:18:37.677982+00:00
-- url     : https://prove2.me/theorems/09064102-e06c-4c23-8db4-09743f9470f9
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_b1.hex_d6.Def_dusart_mesh_upper_group301_part00
import Definitions.hex_54.hex_b7.Def_dusart_mesh_upper_group301_part01
import Definitions.hex_a0.hex_dd.Def_dusart_mesh_upper_group301_part02
import Definitions.hex_08.hex_f4.Def_dusart_mesh_upper_group301_part03
import Definitions.hex_0b.hex_2d.Def_dusart_mesh_upper_group301_part04
import Definitions.hex_17.hex_c3.Def_dusart_mesh_upper_group301_part05
import Definitions.hex_58.hex_67.Def_dusart_mesh_upper_group301_part06
import Definitions.hex_73.hex_b0.Def_dusart_mesh_upper_group301_part07
import Definitions.hex_cc.hex_e1.Def_dusart_mesh_upper_group301_part08
import Definitions.hex_f4.hex_57.Def_dusart_mesh_upper_group301_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g301 : DusartNumeric.GenericSpec 3438665984 3455443200 3438590005932055 3455372801348726 := by
 intro S step compose
 exact (compose (g301_part0 S step @compose) (compose (g301_part1 S step @compose) (compose (g301_part2 S step @compose) (compose (g301_part3 S step @compose) (compose (g301_part4 S step @compose) (compose (g301_part5 S step @compose) (compose (g301_part6 S step @compose) (compose (g301_part7 S step @compose) (compose (g301_part8 S step @compose) (g301_part9 S step @compose))))))))))
end DusartFinitePlain


