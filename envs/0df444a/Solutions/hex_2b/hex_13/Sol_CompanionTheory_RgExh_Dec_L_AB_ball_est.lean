-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.ball_est
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:29:45.449272+00:00
-- url     : https://prove2.me/submissions/a97eeb6d-e91a-45a5-ac86-03adf5d44a13

import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Definitions.hex_47.hex_ce.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2OfLineChain
import Theorems.hex_a6.hex_02.Thm_CompanionTheory_RgExh_Dec_L_AB_one_le_hs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (hn : 0 < n) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (s w R₂ : ℝ) (hw : s ≤ w) (hR₂ : 1 ≤ R₂)
    (hf : LevelF ε f s) :
    ∫⁻ g : S7.UJ ε, {g | Formalism.REAL.hs (S7.toM g) ≤ R₂}.indicator
      (fun g => ‖f (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w)) g ∂Measure.haar < ⊤ := by
  unfold LevelF at hf
  have key : ∀ g : S7.UJ ε, {g | Formalism.REAL.hs (S7.toM g) ≤ R₂}.indicator
      (fun g => ‖f (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ w)) g ≤
      ENNReal.ofReal (R₂ ^ (w - s)) * (‖f (S7.toM g)‖ₑ ^ 2 * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ s)) := by
    intro g
    by_cases hg : Formalism.REAL.hs (S7.toM g) ≤ R₂
    · rw [Set.indicator_of_mem (show g ∈ {g | Formalism.REAL.hs (S7.toM g) ≤ R₂} from hg)]
      have h1 := one_le_hs hn g
      have hpos : 0 < Formalism.REAL.hs (S7.toM g) := by linarith
      have e : Formalism.REAL.hs (S7.toM g) ^ w = Formalism.REAL.hs (S7.toM g) ^ s * Formalism.REAL.hs (S7.toM g) ^ (w - s) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hle : Formalism.REAL.hs (S7.toM g) ^ (w - s) ≤ R₂ ^ (w - s) :=
        Real.rpow_le_rpow hpos.le hg (by linarith)
      rw [e, ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
      calc ‖f (S7.toM g)‖ₑ ^ 2 * (ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ s) * ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ (w - s)))
          ≤ ‖f (S7.toM g)‖ₑ ^ 2 * (ENNReal.ofReal (Formalism.REAL.hs (S7.toM g) ^ s) * ENNReal.ofReal (R₂ ^ (w - s))) := by
            gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (show g ∉ {g | Formalism.REAL.hs (S7.toM g) ≤ R₂} from hg)]
      exact bot_le
  refine lt_of_le_of_lt (lintegral_mono key) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
end CompanionTheory.RgExh.Dec.L.AB
