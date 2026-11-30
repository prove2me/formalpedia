-- Prove2me | Definitions.hex_43.hex_29.Def_dusart_mesh_upper_group244
-- name    : dusart_mesh_upper_group244
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:01:51.264439+00:00
-- url     : https://prove2.me/theorems/43295856-aa6c-43bf-aa4d-107429ccac50
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_32.hex_00.Def_dusart_mesh_upper_group244_part00
import Definitions.hex_a8.hex_c0.Def_dusart_mesh_upper_group244_part01
import Definitions.hex_1c.hex_c6.Def_dusart_mesh_upper_group244_part02
import Definitions.hex_d3.hex_90.Def_dusart_mesh_upper_group244_part03
import Definitions.hex_f8.hex_fb.Def_dusart_mesh_upper_group244_part04
import Definitions.hex_6b.hex_25.Def_dusart_mesh_upper_group244_part05
import Definitions.hex_69.hex_69.Def_dusart_mesh_upper_group244_part06
import Definitions.hex_59.hex_82.Def_dusart_mesh_upper_group244_part07
import Definitions.hex_45.hex_5a.Def_dusart_mesh_upper_group244_part08
import Definitions.hex_14.hex_74.Def_dusart_mesh_upper_group244_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g244 : DusartNumeric.GenericSpec 2482364672 2499141888 2482322284703928 2499083701534043 := by
 intro S step compose
 exact (compose (g244_part0 S step @compose) (compose (g244_part1 S step @compose) (compose (g244_part2 S step @compose) (compose (g244_part3 S step @compose) (compose (g244_part4 S step @compose) (compose (g244_part5 S step @compose) (compose (g244_part6 S step @compose) (compose (g244_part7 S step @compose) (compose (g244_part8 S step @compose) (g244_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g244


