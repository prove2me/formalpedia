-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Tm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:30:18.217413+00:00
-- url     : https://prove2.me/submissions/d94d5516-d912-49bb-8441-5914537d3d5e

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Theorems.hex_82.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Tminus_zero_lat
import Theorems.hex_a5.hex_c4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Tminus_not_lat
import Theorems.hex_c0.hex_a0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_FQ_zero_off

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {j : ℕ} (v : X.Pl) {F : X.Fm j} (hF : F ∈ X.FQ j) : X.Tm v 0 j F = F := by
  funext c L
  show (X.Pj j).Tminus (X.vJ j v) 0 (F c) L = F c L
  by_cases hL : IsLattice ((X.Pj j).W (X.vJ j v)) (L (X.vJ j v))
  · exact Tminus_zero_lat _ _ _ _ hL
  · rw [Tminus_not_lat _ _ _ _ _ hL, FQ_zero_off X hF c L fun h => hL (h _)]
end Formalism.MainNotions.FormalGroupSystem.Pf
