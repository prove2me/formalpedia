-- Prove2me | Definitions.hex_18.hex_5a.Def_dusart_mesh_upper_group578
-- name    : dusart_mesh_upper_group578
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:03:58.252982+00:00
-- url     : https://prove2.me/theorems/185a9aaf-8b33-4762-ad86-50a33c43ebbe
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_52.hex_39.Def_dusart_mesh_upper_group578_part00
import Definitions.hex_ea.hex_fe.Def_dusart_mesh_upper_group578_part01
import Definitions.hex_e0.hex_e4.Def_dusart_mesh_upper_group578_part02
import Definitions.hex_28.hex_bc.Def_dusart_mesh_upper_group578_part03
import Definitions.hex_2f.hex_cc.Def_dusart_mesh_upper_group578_part04
import Definitions.hex_35.hex_90.Def_dusart_mesh_upper_group578_part05
import Definitions.hex_a0.hex_d9.Def_dusart_mesh_upper_group578_part06
import Definitions.hex_db.hex_1f.Def_dusart_mesh_upper_group578_part07
import Definitions.hex_ca.hex_bc.Def_dusart_mesh_upper_group578_part08
import Definitions.hex_dc.hex_d2.Def_dusart_mesh_upper_group578_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g578 : DusartNumeric.GenericSpec 8085954816 8102732032 8085876050466959 8102654475637164 := by
 intro S step compose
 exact (compose (g578_part0 S step @compose) (compose (g578_part1 S step @compose) (compose (g578_part2 S step @compose) (compose (g578_part3 S step @compose) (compose (g578_part4 S step @compose) (compose (g578_part5 S step @compose) (compose (g578_part6 S step @compose) (compose (g578_part7 S step @compose) (compose (g578_part8 S step @compose) (g578_part9 S step @compose))))))))))
end DusartFinitePlain


