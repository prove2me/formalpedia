-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.cf_AhatV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:07.408908+00:00
-- url     : https://prove2.me/submissions/0cda1fb6-eced-421e-bd68-090526f0b5bf

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_91.hex_23.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_cf_vvV
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_hDrb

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
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
open Formalism.MainNotions.LevelRaisingOperators.Setup
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Setup r E)
  {f : (Fin (r + 1) → ℂ) → ℂ}
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (hf : S.HO f) (Y : ℂ) : CommF S.U f (Formalism.MainNotions.S.LevR.AhatV (E := E) r Y) :=
  (CommF.mulF S.hDrb).comp (S.cf_vvV hf Y r le_rfl 0)
end Formalism.MainNotions.LevelRaisingOperators.Setup
