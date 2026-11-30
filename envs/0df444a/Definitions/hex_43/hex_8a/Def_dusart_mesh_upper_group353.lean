-- Prove2me | Definitions.hex_43.hex_8a.Def_dusart_mesh_upper_group353
-- name    : dusart_mesh_upper_group353
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:34:14.260984+00:00
-- url     : https://prove2.me/theorems/438a0c58-c56f-40c5-9657-f3c019aabf7e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a2.hex_94.Def_dusart_mesh_upper_group353_part00
import Definitions.hex_6f.hex_64.Def_dusart_mesh_upper_group353_part01
import Definitions.hex_81.hex_f9.Def_dusart_mesh_upper_group353_part02
import Definitions.hex_21.hex_e0.Def_dusart_mesh_upper_group353_part03
import Definitions.hex_14.hex_88.Def_dusart_mesh_upper_group353_part04
import Definitions.hex_f0.hex_72.Def_dusart_mesh_upper_group353_part05
import Definitions.hex_e8.hex_1d.Def_dusart_mesh_upper_group353_part06
import Definitions.hex_bf.hex_8e.Def_dusart_mesh_upper_group353_part07
import Definitions.hex_06.hex_f2.Def_dusart_mesh_upper_group353_part08
import Definitions.hex_14.hex_aa.Def_dusart_mesh_upper_group353_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g353 : DusartNumeric.GenericSpec 4311081216 4327858432 4311003407231951 4327783569067626 := by
 intro S step compose
 exact (compose (g353_part0 S step @compose) (compose (g353_part1 S step @compose) (compose (g353_part2 S step @compose) (compose (g353_part3 S step @compose) (compose (g353_part4 S step @compose) (compose (g353_part5 S step @compose) (compose (g353_part6 S step @compose) (compose (g353_part7 S step @compose) (compose (g353_part8 S step @compose) (g353_part9 S step @compose))))))))))
end DusartFinitePlain


