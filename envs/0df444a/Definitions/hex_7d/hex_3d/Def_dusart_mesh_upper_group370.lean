-- Prove2me | Definitions.hex_7d.hex_3d.Def_dusart_mesh_upper_group370
-- name    : dusart_mesh_upper_group370
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:35:33.365406+00:00
-- url     : https://prove2.me/theorems/7d3db358-60ea-44be-ae8b-107638fbf5f0
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_09.hex_10.Def_dusart_mesh_upper_group370_part00
import Definitions.hex_64.hex_35.Def_dusart_mesh_upper_group370_part01
import Definitions.hex_4c.hex_88.Def_dusart_mesh_upper_group370_part02
import Definitions.hex_8c.hex_d3.Def_dusart_mesh_upper_group370_part03
import Definitions.hex_22.hex_c5.Def_dusart_mesh_upper_group370_part04
import Definitions.hex_74.hex_84.Def_dusart_mesh_upper_group370_part05
import Definitions.hex_dd.hex_91.Def_dusart_mesh_upper_group370_part06
import Definitions.hex_a4.hex_de.Def_dusart_mesh_upper_group370_part07
import Definitions.hex_f3.hex_73.Def_dusart_mesh_upper_group370_part08
import Definitions.hex_4a.hex_32.Def_dusart_mesh_upper_group370_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g370 : DusartNumeric.GenericSpec 4596293888 4613071104 4596229836904549 4613007872066884 := by
 intro S step compose
 exact (compose (g370_part0 S step @compose) (compose (g370_part1 S step @compose) (compose (g370_part2 S step @compose) (compose (g370_part3 S step @compose) (compose (g370_part4 S step @compose) (compose (g370_part5 S step @compose) (compose (g370_part6 S step @compose) (compose (g370_part7 S step @compose) (compose (g370_part8 S step @compose) (g370_part9 S step @compose))))))))))
end DusartFinitePlain


