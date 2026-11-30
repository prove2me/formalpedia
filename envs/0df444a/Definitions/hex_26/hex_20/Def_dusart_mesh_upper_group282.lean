-- Prove2me | Definitions.hex_26.hex_20.Def_dusart_mesh_upper_group282
-- name    : dusart_mesh_upper_group282
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:12:15.676525+00:00
-- url     : https://prove2.me/theorems/26206375-d4e3-4c51-8c15-22f24e21683f
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_09.hex_9a.Def_dusart_mesh_upper_group282_part00
import Definitions.hex_c9.hex_0e.Def_dusart_mesh_upper_group282_part01
import Definitions.hex_d4.hex_2b.Def_dusart_mesh_upper_group282_part02
import Definitions.hex_05.hex_5a.Def_dusart_mesh_upper_group282_part03
import Definitions.hex_9a.hex_f8.Def_dusart_mesh_upper_group282_part04
import Definitions.hex_21.hex_8b.Def_dusart_mesh_upper_group282_part05
import Definitions.hex_51.hex_e4.Def_dusart_mesh_upper_group282_part06
import Definitions.hex_e6.hex_95.Def_dusart_mesh_upper_group282_part07
import Definitions.hex_b9.hex_19.Def_dusart_mesh_upper_group282_part08
import Definitions.hex_a7.hex_68.Def_dusart_mesh_upper_group282_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g282 : DusartNumeric.GenericSpec 3119898880 3136676096 3119836975067355 3136611622718680 := by
 intro S step compose
 exact (compose (g282_part0 S step @compose) (compose (g282_part1 S step @compose) (compose (g282_part2 S step @compose) (compose (g282_part3 S step @compose) (compose (g282_part4 S step @compose) (compose (g282_part5 S step @compose) (compose (g282_part6 S step @compose) (compose (g282_part7 S step @compose) (compose (g282_part8 S step @compose) (g282_part9 S step @compose))))))))))
end DusartFinitePlain


