-- Prove2me | Definitions.hex_d0.hex_cd.Def_dusart_mesh_upper_group639
-- name    : dusart_mesh_upper_group639
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:26:28.081155+00:00
-- url     : https://prove2.me/theorems/d0cda596-26ca-48f9-9097-9559b924d7cb
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_db.hex_cd.Def_dusart_mesh_upper_group639_part00
import Definitions.hex_df.hex_ba.Def_dusart_mesh_upper_group639_part01
import Definitions.hex_e2.hex_8a.Def_dusart_mesh_upper_group639_part02
import Definitions.hex_ae.hex_e2.Def_dusart_mesh_upper_group639_part03
import Definitions.hex_16.hex_af.Def_dusart_mesh_upper_group639_part04
import Definitions.hex_17.hex_26.Def_dusart_mesh_upper_group639_part05
import Definitions.hex_5a.hex_31.Def_dusart_mesh_upper_group639_part06
import Definitions.hex_fb.hex_af.Def_dusart_mesh_upper_group639_part07
import Definitions.hex_9c.hex_37.Def_dusart_mesh_upper_group639_part08
import Definitions.hex_f4.hex_3c.Def_dusart_mesh_upper_group639_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g639 : DusartNumeric.GenericSpec 9109364992 9126142208 9109271493254758 9126052554537223 := by
 intro S step compose
 exact (compose (g639_part0 S step @compose) (compose (g639_part1 S step @compose) (compose (g639_part2 S step @compose) (compose (g639_part3 S step @compose) (compose (g639_part4 S step @compose) (compose (g639_part5 S step @compose) (compose (g639_part6 S step @compose) (compose (g639_part7 S step @compose) (compose (g639_part8 S step @compose) (g639_part9 S step @compose))))))))))
end DusartFinitePlain


