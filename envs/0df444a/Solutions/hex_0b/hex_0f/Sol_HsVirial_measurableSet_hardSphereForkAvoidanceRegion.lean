-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereForkAvoidanceRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:31.402244+00:00
-- url     : https://prove2.me/submissions/8d8f4a4d-4546-444d-b36e-e188a3413bb1

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Theorems.hex_93.hex_3e.Thm_HsVirial_measurableSet_hardSphereForkEvent


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (P : Finset (HardSphereForkTriple k)) :
    MeasurableSet (hardSphereForkAvoidanceRegion T P) := by
  rw [show hardSphereForkAvoidanceRegion T P =
      ⋂ f ∈ P, (hardSphereForkEventOfTriple T f)ᶜ by rfl]
  exact P.measurableSet_biInter (fun f hf =>
    (measurableSet_hardSphereForkEvent T f.1 f.2.1 f.2.2).compl)
end HsVirial
