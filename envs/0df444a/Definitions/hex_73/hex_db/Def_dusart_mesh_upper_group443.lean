-- Prove2me | Definitions.hex_73.hex_db.Def_dusart_mesh_upper_group443
-- name    : dusart_mesh_upper_group443
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:37.837729+00:00
-- url     : https://prove2.me/theorems/73db8f22-eca3-47e0-82a0-8bb4eb4ee9fd
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_50.hex_f9.Def_dusart_mesh_upper_group443_part00
import Definitions.hex_18.hex_2e.Def_dusart_mesh_upper_group443_part01
import Definitions.hex_b0.hex_5b.Def_dusart_mesh_upper_group443_part02
import Definitions.hex_0e.hex_c1.Def_dusart_mesh_upper_group443_part03
import Definitions.hex_c0.hex_70.Def_dusart_mesh_upper_group443_part04
import Definitions.hex_cf.hex_b9.Def_dusart_mesh_upper_group443_part05
import Definitions.hex_0e.hex_c9.Def_dusart_mesh_upper_group443_part06
import Definitions.hex_d1.hex_3f.Def_dusart_mesh_upper_group443_part07
import Definitions.hex_16.hex_f0.Def_dusart_mesh_upper_group443_part08
import Definitions.hex_e6.hex_9f.Def_dusart_mesh_upper_group443_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g443 : DusartNumeric.GenericSpec 5821030656 5837807872 5820967656865890 5837746654161703 := by
 intro S step compose
 exact (compose (g443_part0 S step @compose) (compose (g443_part1 S step @compose) (compose (g443_part2 S step @compose) (compose (g443_part3 S step @compose) (compose (g443_part4 S step @compose) (compose (g443_part5 S step @compose) (compose (g443_part6 S step @compose) (compose (g443_part7 S step @compose) (compose (g443_part8 S step @compose) (g443_part9 S step @compose))))))))))
end DusartFinitePlain


