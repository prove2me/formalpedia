-- Prove2me | solution 1 for GlobalTheory.DegVol.Swap.mp_topAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:49.17554+00:00
-- url     : https://prove2.me/submissions/cf4726ad-759f-45a4-8b76-5a66475713f6

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_33.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UEmbMulPEl
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Theorems.hex_24.hex_b9.Thm_GlobalTheory_DegVol_Swap_det_rowTop
import Theorems.hex_2b.hex_72.Thm_GlobalTheory_DegVol_Swap_det_skewTop
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_0c.hex_a2.Thm_GlobalTheory_Amp_Swap_mp_of_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.Swap
open GlobalTheory.Amp.Swap
variable {k r j : ℕ}
namespace GlobalTheory.DegVol.Swap
theorem _root_.solution (u : Matrix (Fin r) (Fin r) ℂ) (hu : ∀ a c : Fin r, ¬ j ≤ a.val → j ≤ c.val → u a c = 0)
    (hn : IsNilpotent (u - 1)) : MeasurePreserving (topAct (k := k) (j := j) u) volume volume := by
  haveI h0 : (volume : Measure (Fin (k + 1) → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI h1 : (volume : Measure ({a : Fin r // j ≤ a.val} → Fin (k + 1) → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  haveI h2 : (volume : Measure ({p : UT r // j ≤ p.1.1.val} → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI h3 : (volume : Measure (STop r j)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact (mp_of_det volume _ (det_rowTop u hu hn)).prod (mp_of_det volume _ (det_skewTop u hu hn))
end GlobalTheory.DegVol.Swap
