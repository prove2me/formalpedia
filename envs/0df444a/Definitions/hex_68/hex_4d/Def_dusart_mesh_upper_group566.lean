-- Prove2me | Definitions.hex_68.hex_4d.Def_dusart_mesh_upper_group566
-- name    : dusart_mesh_upper_group566
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:35.582459+00:00
-- url     : https://prove2.me/theorems/684d8084-f49b-47d0-9989-509fc77b727d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_7d.hex_0d.Def_dusart_mesh_upper_group566_part00
import Definitions.hex_12.hex_61.Def_dusart_mesh_upper_group566_part01
import Definitions.hex_96.hex_db.Def_dusart_mesh_upper_group566_part02
import Definitions.hex_a4.hex_23.Def_dusart_mesh_upper_group566_part03
import Definitions.hex_40.hex_2e.Def_dusart_mesh_upper_group566_part04
import Definitions.hex_e5.hex_44.Def_dusart_mesh_upper_group566_part05
import Definitions.hex_26.hex_54.Def_dusart_mesh_upper_group566_part06
import Definitions.hex_f4.hex_71.Def_dusart_mesh_upper_group566_part07
import Definitions.hex_fc.hex_27.Def_dusart_mesh_upper_group566_part08
import Definitions.hex_00.hex_85.Def_dusart_mesh_upper_group566_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g566 : DusartNumeric.GenericSpec 7884628224 7901405440 7884507249958122 7901279936113055 := by
 intro S step compose
 exact (compose (g566_part0 S step @compose) (compose (g566_part1 S step @compose) (compose (g566_part2 S step @compose) (compose (g566_part3 S step @compose) (compose (g566_part4 S step @compose) (compose (g566_part5 S step @compose) (compose (g566_part6 S step @compose) (compose (g566_part7 S step @compose) (compose (g566_part8 S step @compose) (g566_part9 S step @compose))))))))))
end DusartFinitePlain


