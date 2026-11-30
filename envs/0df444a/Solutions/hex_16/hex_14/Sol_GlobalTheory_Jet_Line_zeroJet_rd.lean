-- Prove2me | solution 1 for GlobalTheory.Jet.Line.zeroJet_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:20:31.04513+00:00
-- url     : https://prove2.me/submissions/251a6864-73a7-449f-a99d-645168225c79

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IteratedDerivLine
import Theorems.hex_cf.hex_2e.Thm_GlobalTheory_Jet_Line_smooth_word
import Theorems.hex_e8.hex_a1.Thm_GlobalTheory_Jet_Line_word_append
import Theorems.hex_34.hex_c9.Thm_GlobalTheory_Jet_Line_one_mem
import Theorems.hex_5e.hex_9a.Thm_GlobalTheory_Jet_Line_zeroJet_sum
import Theorems.hex_f7.hex_7f.Thm_GlobalTheory_Jet_Line_rd_eq_sum
import Theorems.hex_0d.hex_11.Thm_Formalism_REAL_rdSmooth
import Theorems.hex_a6.hex_5e.Thm_GlobalTheory_Dec_Eword_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Line
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Jet.Line
theorem _root_.solution {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (hf : ZeroJet ε f) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : inG ε X) : ZeroJet ε (Rd X f) := by
  refine ⟨rdSmooth n ε _ _ hf.1 hX, fun w => ?_⟩
  rw [Eword_congr ε (rd_eq_sum hf.1 hX) w 1 one_mem]
  refine (zeroJet_sum Finset.univ (fun p : Fin n × Fin n => X p.1 p.2) (fun p => Eab ε p.1 p.2 f)
    (fun p => ⟨smooth_word hf.1 [p], fun v => ?_⟩)).2 w
  have := hf.2 (v ++ [p])
  rwa [word_append] at this
end GlobalTheory.Jet.Line
