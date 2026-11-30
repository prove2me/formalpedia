-- Prove2me | solution 1 for HsVirial.hardSphereForkPacking_card_le_nu
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:57.772754+00:00
-- url     : https://prove2.me/submissions/dade3224-76af-4bd4-aa14-90e7240da12e

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat}
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    P.card ≤ hardSphereNu T := by
  classical
  apply Finset.le_sup
  rw [hardSphereForkPackings]
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ P), hP⟩
end HsVirial
