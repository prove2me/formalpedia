-- Prove2me | solution 1 for PI.AprimeInfW.cayPsiU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:46.792616+00:00
-- url     : https://prove2.me/submissions/904e9b8e-e7ee-4538-9fb2-e9aa806ed24d

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpProdSt
import Definitions.hex_57.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ChartChg
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Theorems.hex_50.hex_fb.Thm_PI_AprimeInfW_psiE_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Classical
namespace PI.AprimeInfW
theorem _root_.solution (hS : PsiSmoothU) (hM : PsiMeasU) (hI : PsiInvU) : CayPsiU := by
  intro n ε m h hmh horth ι η _ _ L₀ L₁
  obtain ⟨hc, hd⟩ := hS n ε m h hmh horth ι η L₀ L₁
  exact ⟨psiE ε m h L₀ L₁, hc, psiE_zero ε m h L₀ L₁, hd, hM n ε m h ι η L₀ L₁,
    hI n ε m h hmh horth ι η L₀ L₁⟩
end PI.AprimeInfW
