-- Prove2me | Definitions.hex_db.hex_25.Def_dusart_mesh_upper_group439
-- name    : dusart_mesh_upper_group439
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:48:45.435991+00:00
-- url     : https://prove2.me/theorems/db251321-ed41-469b-8c8d-8cac723fbb42
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_63.hex_c8.Def_dusart_mesh_upper_group439_part00
import Definitions.hex_87.hex_21.Def_dusart_mesh_upper_group439_part01
import Definitions.hex_c4.hex_8f.Def_dusart_mesh_upper_group439_part02
import Definitions.hex_ac.hex_40.Def_dusart_mesh_upper_group439_part03
import Definitions.hex_de.hex_3a.Def_dusart_mesh_upper_group439_part04
import Definitions.hex_79.hex_10.Def_dusart_mesh_upper_group439_part05
import Definitions.hex_08.hex_ff.Def_dusart_mesh_upper_group439_part06
import Definitions.hex_45.hex_4a.Def_dusart_mesh_upper_group439_part07
import Definitions.hex_c5.hex_89.Def_dusart_mesh_upper_group439_part08
import Definitions.hex_f1.hex_c9.Def_dusart_mesh_upper_group439_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g439 : DusartNumeric.GenericSpec 5753921792 5770699008 5753877238288083 5770645078032596 := by
 intro S step compose
 exact (compose (g439_part0 S step @compose) (compose (g439_part1 S step @compose) (compose (g439_part2 S step @compose) (compose (g439_part3 S step @compose) (compose (g439_part4 S step @compose) (compose (g439_part5 S step @compose) (compose (g439_part6 S step @compose) (compose (g439_part7 S step @compose) (compose (g439_part8 S step @compose) (g439_part9 S step @compose))))))))))
end DusartFinitePlain


