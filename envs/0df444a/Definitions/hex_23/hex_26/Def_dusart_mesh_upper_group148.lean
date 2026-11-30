-- Prove2me | Definitions.hex_23.hex_26.Def_dusart_mesh_upper_group148
-- name    : dusart_mesh_upper_group148
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:27.22175+00:00
-- url     : https://prove2.me/theorems/2326d108-4da9-4fd6-861f-5f5e31d3e3f7
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d9.hex_b2.Def_dusart_mesh_upper_group148_part00
import Definitions.hex_c0.hex_52.Def_dusart_mesh_upper_group148_part01
import Definitions.hex_f3.hex_0a.Def_dusart_mesh_upper_group148_part02
import Definitions.hex_d5.hex_df.Def_dusart_mesh_upper_group148_part03
import Definitions.hex_1e.hex_b1.Def_dusart_mesh_upper_group148_part04
import Definitions.hex_2b.hex_b9.Def_dusart_mesh_upper_group148_part05
import Definitions.hex_fa.hex_9d.Def_dusart_mesh_upper_group148_part06
import Definitions.hex_70.hex_f5.Def_dusart_mesh_upper_group148_part07
import Definitions.hex_a9.hex_88.Def_dusart_mesh_upper_group148_part08
import Definitions.hex_e5.hex_90.Def_dusart_mesh_upper_group148_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g148 : DusartNumeric.GenericSpec 871751936 888529152 871725036496747 888495761170712 := by
 intro S step compose
 exact (compose (g148_part0 S step @compose) (compose (g148_part1 S step @compose) (compose (g148_part2 S step @compose) (compose (g148_part3 S step @compose) (compose (g148_part4 S step @compose) (compose (g148_part5 S step @compose) (compose (g148_part6 S step @compose) (compose (g148_part7 S step @compose) (compose (g148_part8 S step @compose) (g148_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g148


