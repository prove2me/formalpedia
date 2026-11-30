-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.stLevel_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:19:41.564676+00:00
-- url     : https://prove2.me/submissions/4d0ab1b3-43ce-455f-a281-b34f8b1441da

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_5d.hex_ab.Thm_Formalism_MainNotions_LevelRaisingOperators_level_rules_base_context_of_known

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR Formalism.MainNotions.S.TopsChoicePartA
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution {C Cv C1 C2 : ℝ}
    (hOm : ∀ Lt : Lev, Lt.Std → Formalism.MainNotions.S.UnitaryLevelOperators.stOm (Lt.k0 + 1) Lt.r Lt.z Lt.z') (H : stLevelOpen C Cv C1 C2) :
    Formalism.MainNotions.S.UnitaryLevelOperators.stLevel C Cv C1 C2 := by
  intro Lt u u' I hr h1 h2 R hR
  obtain ⟨h, SS, a, b, c, d, e, f, g⟩ := H Lt u u' I hr h1 h2 R hR
  exact ⟨h, SS, a, b, level_rules_base_context_of_known Lt u u' I hr R h SS h1.1 c, d, e, f,
    hOm Lt h1.1, g⟩
end Formalism.MainNotions.LevelRaisingOperators
