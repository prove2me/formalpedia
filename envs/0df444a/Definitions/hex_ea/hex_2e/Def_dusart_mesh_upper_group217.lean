-- Prove2me | Definitions.hex_ea.hex_2e.Def_dusart_mesh_upper_group217
-- name    : dusart_mesh_upper_group217
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:03:44.752977+00:00
-- url     : https://prove2.me/theorems/ea2ed772-ed13-4a1a-9668-fd8ea6b93da6
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_a0.hex_a6.Def_dusart_mesh_upper_group217_part00
import Definitions.hex_89.hex_68.Def_dusart_mesh_upper_group217_part01
import Definitions.hex_de.hex_68.Def_dusart_mesh_upper_group217_part02
import Definitions.hex_85.hex_7d.Def_dusart_mesh_upper_group217_part03
import Definitions.hex_38.hex_fb.Def_dusart_mesh_upper_group217_part04
import Definitions.hex_27.hex_7e.Def_dusart_mesh_upper_group217_part05
import Definitions.hex_04.hex_9a.Def_dusart_mesh_upper_group217_part06
import Definitions.hex_c6.hex_86.Def_dusart_mesh_upper_group217_part07
import Definitions.hex_fd.hex_0b.Def_dusart_mesh_upper_group217_part08
import Definitions.hex_74.hex_17.Def_dusart_mesh_upper_group217_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g217 : DusartNumeric.GenericSpec 2029379840 2046157056 2029339248153841 2046118247616594 := by
 intro S step compose
 exact (compose (g217_part0 S step @compose) (compose (g217_part1 S step @compose) (compose (g217_part2 S step @compose) (compose (g217_part3 S step @compose) (compose (g217_part4 S step @compose) (compose (g217_part5 S step @compose) (compose (g217_part6 S step @compose) (compose (g217_part7 S step @compose) (compose (g217_part8 S step @compose) (g217_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g217


