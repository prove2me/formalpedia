-- Prove2me | solution 1 for GlobalTheory.CellDens.LieN.Cond.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:11:15.680572+00:00
-- url     : https://prove2.me/submissions/2c990de5-5105-4695-bce0-eab8c4b74977

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalBlockUnitriangularFlag
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal Nat
noncomputable section
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.LieN
namespace GlobalTheory.CellDens.LieN
namespace Cond
theorem _root_.solution {k r : ℕ} {X Y : Mat k r} (h : Cond k r X) (h' : Cond k r Y) : Cond k r (X + Y) := by
  refine ⟨?_, fun i j hij => by rw [Matrix.add_apply, h.2 i j hij, h'.2 i j hij, add_zero]⟩
  rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm, h.1, h'.1, add_zero]
end Cond
end GlobalTheory.CellDens.LieN
