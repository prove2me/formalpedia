-- Prove2me | Definitions.hex_92.hex_ff.Def_dusart_mesh_upper_group231
-- name    : dusart_mesh_upper_group231
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:04:01.844837+00:00
-- url     : https://prove2.me/theorems/92ff4c95-8ac9-4a29-b5af-82b14dac6378
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_6a.hex_fa.Def_dusart_mesh_upper_group231_part00
import Definitions.hex_94.hex_aa.Def_dusart_mesh_upper_group231_part01
import Definitions.hex_f4.hex_a4.Def_dusart_mesh_upper_group231_part02
import Definitions.hex_0c.hex_ed.Def_dusart_mesh_upper_group231_part03
import Definitions.hex_05.hex_02.Def_dusart_mesh_upper_group231_part04
import Definitions.hex_b5.hex_40.Def_dusart_mesh_upper_group231_part05
import Definitions.hex_e1.hex_4f.Def_dusart_mesh_upper_group231_part06
import Definitions.hex_7f.hex_ba.Def_dusart_mesh_upper_group231_part07
import Definitions.hex_78.hex_55.Def_dusart_mesh_upper_group231_part08
import Definitions.hex_30.hex_5c.Def_dusart_mesh_upper_group231_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g231 : DusartNumeric.GenericSpec 2264260864 2281038080 2264215531732664 2281006415695123 := by
 intro S step compose
 exact (compose (g231_part0 S step @compose) (compose (g231_part1 S step @compose) (compose (g231_part2 S step @compose) (compose (g231_part3 S step @compose) (compose (g231_part4 S step @compose) (compose (g231_part5 S step @compose) (compose (g231_part6 S step @compose) (compose (g231_part7 S step @compose) (compose (g231_part8 S step @compose) (g231_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g231


