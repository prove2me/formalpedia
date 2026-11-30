-- Prove2me | Definitions.hex_52.hex_5b.Def_dusart_mesh_upper_group536
-- name    : dusart_mesh_upper_group536
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:56:18.378727+00:00
-- url     : https://prove2.me/theorems/525b4343-6926-44f8-a38f-7b62ef52eb7a
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_cc.hex_7f.Def_dusart_mesh_upper_group536_part00
import Definitions.hex_10.hex_aa.Def_dusart_mesh_upper_group536_part01
import Definitions.hex_61.hex_1d.Def_dusart_mesh_upper_group536_part02
import Definitions.hex_14.hex_d5.Def_dusart_mesh_upper_group536_part03
import Definitions.hex_37.hex_7e.Def_dusart_mesh_upper_group536_part04
import Definitions.hex_1d.hex_4b.Def_dusart_mesh_upper_group536_part05
import Definitions.hex_df.hex_d6.Def_dusart_mesh_upper_group536_part06
import Definitions.hex_18.hex_2b.Def_dusart_mesh_upper_group536_part07
import Definitions.hex_e8.hex_1f.Def_dusart_mesh_upper_group536_part08
import Definitions.hex_f1.hex_c6.Def_dusart_mesh_upper_group536_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g536 : DusartNumeric.GenericSpec 7381311744 7398088960 7381210403392629 7397998470388378 := by
 intro S step compose
 exact (compose (g536_part0 S step @compose) (compose (g536_part1 S step @compose) (compose (g536_part2 S step @compose) (compose (g536_part3 S step @compose) (compose (g536_part4 S step @compose) (compose (g536_part5 S step @compose) (compose (g536_part6 S step @compose) (compose (g536_part7 S step @compose) (compose (g536_part8 S step @compose) (g536_part9 S step @compose))))))))))
end DusartFinitePlain


