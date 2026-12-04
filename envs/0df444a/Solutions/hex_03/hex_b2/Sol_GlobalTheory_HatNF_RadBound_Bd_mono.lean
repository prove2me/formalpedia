-- Prove2me | solution 1 for GlobalTheory.HatNF.RadBound.Bd.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:10:24.732164+00:00
-- url     : https://prove2.me/submissions/9d5779ac-62ea-486d-bf30-c390f50e3664

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_25.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedOfMemBoundedFactorsMonoidStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersMemNormalFormProductSpanStatement
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ListProdHatLettersMemNormalFormProductSpanStatement
import Definitions.hex_81.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelationsStatement
import Definitions.hex_55.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedRadialOpsClosureAndFunctionsStatement
import Definitions.hex_1d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorColumnMemNormalFormProductSpanStatement
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersProdMulMultiplierLeibnizStatement
import Definitions.hex_75.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordOperatorRadialPointwiseBound
import Theorems.hex_55.hex_1d.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_wt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RadBound
variable {ι α : Type}
variable {p : ι → Prop} {ok : α → Prop} {val : α → ι → ℝ}
namespace GlobalTheory.HatNF.RadBound
namespace Bd
theorem _root_.solution {wt wt' f g u : ι → ℝ} {K : ℝ} (hK : 0 ≤ K) (hu : ∀ i, p i → 0 ≤ u i)
    (hg : Bd p ok val wt g) (hfg : ∀ i, p i → f i ≤ K * u i * g i) (hw : ∀ i, p i → wt' i = u i * wt i) :
    Bd p ok val wt' f := by
  obtain ⟨C, Ts, hC, hT, h⟩ := hg
  refine ⟨K * C, Ts, mul_nonneg hK hC, hT, fun i hi => (hfg i hi).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (h i hi) (mul_nonneg hK (hu i hi))
  rw [hw i hi]
  refine this.trans (le_of_eq ?_)
  ring
end Bd
end GlobalTheory.HatNF.RadBound
