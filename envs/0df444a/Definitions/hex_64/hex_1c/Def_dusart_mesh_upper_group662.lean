-- Prove2me | Definitions.hex_64.hex_1c.Def_dusart_mesh_upper_group662
-- name    : dusart_mesh_upper_group662
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:13:05.138981+00:00
-- url     : https://prove2.me/theorems/641ceda6-57a5-438e-bfde-2f245faf328d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d8.hex_43.Def_dusart_mesh_upper_group662_part00
import Definitions.hex_47.hex_08.Def_dusart_mesh_upper_group662_part01
import Definitions.hex_f8.hex_fa.Def_dusart_mesh_upper_group662_part02
import Definitions.hex_53.hex_27.Def_dusart_mesh_upper_group662_part03
import Definitions.hex_b7.hex_18.Def_dusart_mesh_upper_group662_part04
import Definitions.hex_c1.hex_ec.Def_dusart_mesh_upper_group662_part05
import Definitions.hex_5a.hex_1d.Def_dusart_mesh_upper_group662_part06
import Definitions.hex_05.hex_45.Def_dusart_mesh_upper_group662_part07
import Definitions.hex_02.hex_93.Def_dusart_mesh_upper_group662_part08
import Definitions.hex_ea.hex_c7.Def_dusart_mesh_upper_group662_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g662 : DusartNumeric.GenericSpec 9495240960 9512018176 9495154464216269 9511925213794728 := by
 intro S step compose
 exact (compose (g662_part0 S step @compose) (compose (g662_part1 S step @compose) (compose (g662_part2 S step @compose) (compose (g662_part3 S step @compose) (compose (g662_part4 S step @compose) (compose (g662_part5 S step @compose) (compose (g662_part6 S step @compose) (compose (g662_part7 S step @compose) (compose (g662_part8 S step @compose) (g662_part9 S step @compose))))))))))
end DusartFinitePlain


