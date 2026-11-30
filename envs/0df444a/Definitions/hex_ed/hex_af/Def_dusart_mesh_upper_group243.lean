-- Prove2me | Definitions.hex_ed.hex_af.Def_dusart_mesh_upper_group243
-- name    : dusart_mesh_upper_group243
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:05:36.051404+00:00
-- url     : https://prove2.me/theorems/edafc467-1f87-458d-afa5-59f386e6807d
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ff.hex_ea.Def_dusart_mesh_upper_group243_part00
import Definitions.hex_12.hex_38.Def_dusart_mesh_upper_group243_part01
import Definitions.hex_01.hex_87.Def_dusart_mesh_upper_group243_part02
import Definitions.hex_fa.hex_06.Def_dusart_mesh_upper_group243_part03
import Definitions.hex_e5.hex_50.Def_dusart_mesh_upper_group243_part04
import Definitions.hex_7c.hex_26.Def_dusart_mesh_upper_group243_part05
import Definitions.hex_de.hex_e5.Def_dusart_mesh_upper_group243_part06
import Definitions.hex_95.hex_5b.Def_dusart_mesh_upper_group243_part07
import Definitions.hex_f0.hex_76.Def_dusart_mesh_upper_group243_part08
import Definitions.hex_6e.hex_d8.Def_dusart_mesh_upper_group243_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g243 : DusartNumeric.GenericSpec 2465587456 2482364672 2465527084676260 2482322284703928 := by
 intro S step compose
 exact (compose (g243_part0 S step @compose) (compose (g243_part1 S step @compose) (compose (g243_part2 S step @compose) (compose (g243_part3 S step @compose) (compose (g243_part4 S step @compose) (compose (g243_part5 S step @compose) (compose (g243_part6 S step @compose) (compose (g243_part7 S step @compose) (compose (g243_part8 S step @compose) (g243_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g243


