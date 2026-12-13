-- Prove2me | Definitions.hex_83.hex_49.Def_TG24E3final
-- name    : TG24E3final
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T02:05:34.836469+00:00
-- url     : https://prove2.me/theorems/8349cd89-4029-512f-8038-11506cc9c568
-- title:
--   Type I port chunk TG24E3final
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG24E3final
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_c4.hex_ad.Def_TG24E3c1
import Definitions.hex_53.hex_15.Def_TG24E3c2
import Definitions.hex_81.hex_d7.Def_TG24E3c3
import Definitions.hex_0a.hex_33.Def_TG24E3c4
import Definitions.hex_a1.hex_55.Def_TG24E3c5
import Definitions.hex_1d.hex_f2.Def_TG24E3phi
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


