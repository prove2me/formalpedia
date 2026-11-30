-- Prove2me | solution 1 for GlobalTheory.FrobInt.valuationRing_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:45:23.964054+00:00
-- url     : https://prove2.me/submissions/fd58855b-777e-41f0-8d2f-323ad416e177

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Theorems.hex_f3.hex_50.Thm_GlobalTheory_FrobInt_dvd_total_tilt
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.FrobInt
namespace GlobalTheory.FrobInt
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ValuationRing (OCb l) := by
  have : IsAdicComplete (Ideal.span {((l : ℕ) : OC l)}) (OC l) :=
    GlobalTheory.PadicComplexHost.isAdicComplete l
  exact ValuationRing.iff_dvd_total.2 ⟨fun a b => dvd_total_tilt a b⟩
end GlobalTheory.FrobInt
