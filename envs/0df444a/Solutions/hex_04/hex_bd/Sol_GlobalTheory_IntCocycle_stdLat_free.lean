-- Prove2me | solution 1 for GlobalTheory.IntCocycle.stdLat_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:46.589114+00:00
-- url     : https://prove2.me/submissions/18deb8e0-e8af-403d-9449-6a32279b49d7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleCoboundary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.IntCocycle
namespace GlobalTheory.IntCocycle
theorem _root_.solution (g : ℕ) : Module.Free ℤ (stdLat g) := by
  have hli : LinearIndependent ℤ (Pi.basisFun ℝ (Fin g ⊕ Fin g)) :=
    (Pi.basisFun ℝ (Fin g ⊕ Fin g)).linearIndependent.restrict_scalars' ℤ
  exact Module.Free.of_basis (Module.Basis.span hli)
end GlobalTheory.IntCocycle
