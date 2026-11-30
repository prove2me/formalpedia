-- Prove2me | Definitions.hex_15.hex_0f.Def_dusart_mesh_upper_group661
-- name    : dusart_mesh_upper_group661
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:12:32.265+00:00
-- url     : https://prove2.me/theorems/150fbb6c-1be3-475d-90d7-faf288e73699
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_76.hex_ce.Def_dusart_mesh_upper_group661_part00
import Definitions.hex_57.hex_53.Def_dusart_mesh_upper_group661_part01
import Definitions.hex_b3.hex_73.Def_dusart_mesh_upper_group661_part02
import Definitions.hex_37.hex_30.Def_dusart_mesh_upper_group661_part03
import Definitions.hex_cb.hex_48.Def_dusart_mesh_upper_group661_part04
import Definitions.hex_5e.hex_3e.Def_dusart_mesh_upper_group661_part05
import Definitions.hex_76.hex_cd.Def_dusart_mesh_upper_group661_part06
import Definitions.hex_dc.hex_02.Def_dusart_mesh_upper_group661_part07
import Definitions.hex_83.hex_ad.Def_dusart_mesh_upper_group661_part08
import Definitions.hex_94.hex_31.Def_dusart_mesh_upper_group661_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g661 : DusartNumeric.GenericSpec 9478463744 9495240960 9478373058441958 9495154464216269 := by
 intro S step compose
 exact (compose (g661_part0 S step @compose) (compose (g661_part1 S step @compose) (compose (g661_part2 S step @compose) (compose (g661_part3 S step @compose) (compose (g661_part4 S step @compose) (compose (g661_part5 S step @compose) (compose (g661_part6 S step @compose) (compose (g661_part7 S step @compose) (compose (g661_part8 S step @compose) (g661_part9 S step @compose))))))))))
end DusartFinitePlain


