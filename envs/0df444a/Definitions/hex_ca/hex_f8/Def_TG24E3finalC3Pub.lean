-- Prove2me | Definitions.hex_ca.hex_f8.Def_TG24E3finalC3Pub
-- name    : TG24E3finalC3Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T03:38:04.030521+00:00
-- url     : https://prove2.me/theorems/caf83585-8fcf-5bb7-a5c1-5534b1b5ed43
-- title:
--   TG24E3finalC3 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack TG24E3finalC3 for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_fc.hex_65.Def_TG24E3c1C3Pub
import Definitions.hex_0b.hex_4d.Def_TG24E3c2C3Pub
import Definitions.hex_4e.hex_31.Def_TG24E3c3C3Pub
import Definitions.hex_49.hex_c4.Def_TG24E3c4C3Pub
import Definitions.hex_91.hex_c3.Def_TG24E3c5C3Pub
import Definitions.hex_ab.hex_17.Def_TG24E3phiC3Pub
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


