-- Prove2me | solution 1 for HsVirial.hardSphereForkPacking_two_mul_card_le_pred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:55.337406+00:00
-- url     : https://prove2.me/submissions/da10ce43-aeef-4560-8d2d-67be87e597f8

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Theorems.hex_80.hex_f0.Thm_HsVirial_hardSphereForkPacking_three_mul_card_le

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    2 * P.card ≤ k - 1 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hthree := hardSphereForkPacking_three_mul_card_le hP
  omega
end HsVirial
