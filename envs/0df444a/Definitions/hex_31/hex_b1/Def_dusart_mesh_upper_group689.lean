-- Prove2me | Definitions.hex_31.hex_b1.Def_dusart_mesh_upper_group689
-- name    : dusart_mesh_upper_group689
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T00:19:23.797992+00:00
-- url     : https://prove2.me/theorems/31b1f048-a14c-4e49-8837-b68ffe8cd52e
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_f5.hex_25.Def_dusart_mesh_upper_group689_part00
import Definitions.hex_5a.hex_fc.Def_dusart_mesh_upper_group689_part01
import Definitions.hex_bb.hex_a4.Def_dusart_mesh_upper_group689_part02
import Definitions.hex_b4.hex_5c.Def_dusart_mesh_upper_group689_part03
import Definitions.hex_0d.hex_20.Def_dusart_mesh_upper_group689_part04
import Definitions.hex_ef.hex_94.Def_dusart_mesh_upper_group689_part05
import Definitions.hex_f9.hex_27.Def_dusart_mesh_upper_group689_part06
import Definitions.hex_c6.hex_40.Def_dusart_mesh_upper_group689_part07
import Definitions.hex_71.hex_5b.Def_dusart_mesh_upper_group689_part08
import Definitions.hex_1f.hex_c5.Def_dusart_mesh_upper_group689_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g689 : DusartNumeric.GenericSpec 9948225792 9965003008 9948176013851945 9964953263963631 := by
 intro S step compose
 exact (compose (g689_part0 S step @compose) (compose (g689_part1 S step @compose) (compose (g689_part2 S step @compose) (compose (g689_part3 S step @compose) (compose (g689_part4 S step @compose) (compose (g689_part5 S step @compose) (compose (g689_part6 S step @compose) (compose (g689_part7 S step @compose) (compose (g689_part8 S step @compose) (g689_part9 S step @compose))))))))))
end DusartFinitePlain


