-- Prove2me | solution 1 for GlobalTheory.DecGapBound.continuous_toMK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:26:07.776499+00:00
-- url     : https://prove2.me/submissions/dd8ff512-0f5e-40e2-8345-524cd883cfd5

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_b9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecGapOfFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.DecGapBound
namespace GlobalTheory.DecGapBound
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) : Continuous (fun k : KG ε => toMK k) := by
  exact Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
end GlobalTheory.DecGapBound
