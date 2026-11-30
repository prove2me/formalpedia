-- Prove2me | solution 1 for GlobalTheory.SupLawProbe.nzSome_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T18:22:44.907567+00:00
-- url     : https://prove2.me/submissions/960f3b36-62e7-4c3a-b253-a1fb631d2681

import Mathlib
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ChosenEqOfAllRules
import Definitions.hex_00.hex_e4.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_FromTestIffOfValAtCx
import Theorems.hex_81.hex_96.Thm_GlobalTheory_SupLawProbe_evR_one
import Theorems.hex_7b.hex_91.Thm_GlobalTheory_SupLawProbe_fromTest_of_nzSome

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SupLawProbe
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {h : GenFrEx Xo c} {fn : ∀ σ : c.F →+* ℂ, FrPt Xo c (CAt σ) → Ix Dw → ℝ}
  {yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P))}
namespace GlobalTheory.SupLawProbe
theorem _root_.solution : NZSome h (1 : Rul Xo c) ↔ ∃ Z, FT (genFr h Z) := by
  constructor
  · intro hN
    obtain ⟨Z, _, hZ⟩ := fromTest_of_nzSome hN
    exact ⟨Z, hZ⟩
  · rintro ⟨Z, hZ⟩
    refine ⟨Z, ?_⟩
    unfold evC
    rw [evR_one _ hZ]
    exact one_ne_zero
end GlobalTheory.SupLawProbe
