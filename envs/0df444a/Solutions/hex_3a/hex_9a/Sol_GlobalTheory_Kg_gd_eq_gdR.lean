-- Prove2me | solution 1 for GlobalTheory.Kg.gd_eq_gdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:09:30.796257+00:00
-- url     : https://prove2.me/submissions/98538da2-6c38-44c3-8c3e-48999e6b35d8

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg
namespace GlobalTheory.Kg
theorem _root_.solution {P M : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup M] [Module ℂ M] [Module ℝ M]
    [IsScalarTower ℝ ℂ M] (L : P →ₗ[ℝ] Module.End ℂ M) {q : ℕ} (f : P [⋀^Fin q]→ₗ[ℝ] M) :
    GlobalTheory.BorelCoh.gd L f = gdR L f := rfl
end GlobalTheory.Kg
