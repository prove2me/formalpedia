-- Prove2me | solution 1 for Formalism.MainNotions.DiscreteSeriesWeylDimension.isFdeg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:49:32.833414+00:00
-- url     : https://prove2.me/submissions/39ab4939-3df7-4f8a-be40-92013f425362

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Mathlib
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open scoped Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.DiscreteSeriesWeylDimension
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure (Formalism.REAL.UJ ε)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {d : ℝ} (c : NNReal) (hc : 0 < c)
    (h : IsFdeg μ σ d) : IsFdeg ((c : ENNReal) • μ) σ (d / c) := by
  obtain ⟨hd, hI⟩ := h
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc0 : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨div_pos hd (by exact_mod_cast hc), fun v w v' w' =>
    ⟨(hI v w v' w').1.smul_measure ENNReal.coe_ne_top, ?_⟩⟩
  rw [integral_smul_measure, (hI v w v' w').2, ENNReal.coe_toReal, Complex.real_smul, Complex.ofReal_div]
  first
  | (field_simp; done)
  | (field_simp; ring)
end Formalism.MainNotions.DiscreteSeriesWeylDimension
