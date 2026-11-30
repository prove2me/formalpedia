-- Prove2me | Definitions.hex_f1.hex_0c.Def_dusart_mesh_upper_group241
-- name    : dusart_mesh_upper_group241
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:05:01.851364+00:00
-- url     : https://prove2.me/theorems/f10c33b5-31ce-4e1b-8440-5ce91dd34743
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ad.hex_6e.Def_dusart_mesh_upper_group241_part00
import Definitions.hex_fc.hex_50.Def_dusart_mesh_upper_group241_part01
import Definitions.hex_cc.hex_49.Def_dusart_mesh_upper_group241_part02
import Definitions.hex_63.hex_ce.Def_dusart_mesh_upper_group241_part03
import Definitions.hex_45.hex_24.Def_dusart_mesh_upper_group241_part04
import Definitions.hex_e8.hex_21.Def_dusart_mesh_upper_group241_part05
import Definitions.hex_ab.hex_c3.Def_dusart_mesh_upper_group241_part06
import Definitions.hex_a1.hex_82.Def_dusart_mesh_upper_group241_part07
import Definitions.hex_51.hex_f8.Def_dusart_mesh_upper_group241_part08
import Definitions.hex_4a.hex_99.Def_dusart_mesh_upper_group241_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g241 : DusartNumeric.GenericSpec 2432033024 2448810240 2431981220726353 2448758856213625 := by
 intro S step compose
 exact (compose (g241_part0 S step @compose) (compose (g241_part1 S step @compose) (compose (g241_part2 S step @compose) (compose (g241_part3 S step @compose) (compose (g241_part4 S step @compose) (compose (g241_part5 S step @compose) (compose (g241_part6 S step @compose) (compose (g241_part7 S step @compose) (compose (g241_part8 S step @compose) (g241_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g241


