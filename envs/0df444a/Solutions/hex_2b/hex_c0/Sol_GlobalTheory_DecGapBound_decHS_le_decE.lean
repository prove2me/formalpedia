-- Prove2me | solution 1 for GlobalTheory.DecGapBound.decHS_le_decE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:26:10.522216+00:00
-- url     : https://prove2.me/submissions/a3bffb85-f196-48b6-b30f-371a59c73bd6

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
theorem _root_.solution {h d t : ℝ} (q : ℕ) (hh : 0 ≤ h) (hd : 0 ≤ d) (hdt : Real.sqrt 2 * d ≤ t) :
    decHS h q t ≤ decE q h d := by
  unfold GlobalTheory.Dec.decHS GlobalTheory.Count.decE
  apply Real.exp_le_exp.mpr
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have h1 : 2 * d ^ 2 ≤ t ^ 2 := by
    have e : (Real.sqrt 2 * d) ^ 2 = 2 * d ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [← e]
    exact pow_le_pow_left₀ (mul_nonneg hs2.le hd) hdt 2
  have h2 : d / Real.sqrt q ≤ t / Real.sqrt (2 * q) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← div_div]
    have hdt' : d ≤ t / Real.sqrt 2 := by
      rw [le_div_iff₀ hs2]
      linarith
    exact div_le_div_of_nonneg_right hdt' (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonpos_left (min_le_min h1 h2) (by linarith)
end GlobalTheory.DecGapBound
