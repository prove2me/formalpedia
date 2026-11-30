-- Prove2me | Definitions.hex_69.hex_b7.Def_dusart_mesh_upper_group281
-- name    : dusart_mesh_upper_group281
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:11:54.913482+00:00
-- url     : https://prove2.me/theorems/69b78717-6d1e-4090-ba7b-56a85427f35b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_70.hex_14.Def_dusart_mesh_upper_group281_part00
import Definitions.hex_65.hex_be.Def_dusart_mesh_upper_group281_part01
import Definitions.hex_86.hex_91.Def_dusart_mesh_upper_group281_part02
import Definitions.hex_15.hex_47.Def_dusart_mesh_upper_group281_part03
import Definitions.hex_8d.hex_cf.Def_dusart_mesh_upper_group281_part04
import Definitions.hex_14.hex_3a.Def_dusart_mesh_upper_group281_part05
import Definitions.hex_df.hex_a5.Def_dusart_mesh_upper_group281_part06
import Definitions.hex_1c.hex_72.Def_dusart_mesh_upper_group281_part07
import Definitions.hex_ef.hex_07.Def_dusart_mesh_upper_group281_part08
import Definitions.hex_b8.hex_07.Def_dusart_mesh_upper_group281_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g281 : DusartNumeric.GenericSpec 3103121664 3119898880 3103056878052544 3119836975067355 := by
 intro S step compose
 exact (compose (g281_part0 S step @compose) (compose (g281_part1 S step @compose) (compose (g281_part2 S step @compose) (compose (g281_part3 S step @compose) (compose (g281_part4 S step @compose) (compose (g281_part5 S step @compose) (compose (g281_part6 S step @compose) (compose (g281_part7 S step @compose) (compose (g281_part8 S step @compose) (g281_part9 S step @compose))))))))))
end DusartFinitePlain


