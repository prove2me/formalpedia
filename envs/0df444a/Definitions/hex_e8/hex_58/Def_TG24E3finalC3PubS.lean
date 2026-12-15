-- Prove2me | Definitions.hex_e8.hex_58.Def_TG24E3finalC3PubS
-- name    : TG24E3finalC3PubS
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-15T14:40:01.381292+00:00
-- url     : https://prove2.me/theorems/e858e9bc-bb43-5f8b-ab0e-3c03ace2e7b1

import Definitions.hex_20.hex_f2.Def_TG24E3c1C3PubS
import Definitions.hex_ac.hex_20.Def_TG24E3c2C3PubS
import Definitions.hex_80.hex_bc.Def_TG24E3c3C3PubS
import Definitions.hex_aa.hex_70.Def_TG24E3c4C3PubS
import Definitions.hex_20.hex_e3.Def_TG24E3c5C3PubS
import Definitions.hex_5c.hex_a8.Def_TG24E3phiC3PubS
open MeasureTheory
open scoped BigOperators Classical
open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K

def Macc : ℕ := 39974717715721261117728802693483729514802697639698853009160571

set_option maxHeartbeats 0 in
theorem tail_ok : (sV.Phi, outerC sV.tv sV.dl.reverse 5000) = (cP, Macc) := by
  have hP : sV.Phi = cP := phi_ok
  have hC : outerC sV.tv sV.dl.reverse 5000 = Macc := by
    rw [← outerCs_zero sV.tv sV.dl.reverse 5000]
    rw [show (5000 : ℕ) = 2 + (14 + (105 + (864 + 4015))) by norm_num]
    rw [outerCs_add, outerCs_add, outerCs_add, outerCs_add]
    simp only [Nat.reduceAdd, Nat.zero_add]
    rw [c1, c2, c3, c4, c5]
    norm_num [Macc]
  rw [hP, hC]

end TernaryGoldbach.MinorArcs.G2TailNum


