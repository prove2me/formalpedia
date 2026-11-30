-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.Setup.dW_Gs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:53:29.916342+00:00
-- url     : https://prove2.me/submissions/46b90200-66f3-44fa-a954-db9a957197ee

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_bb.hex_f4.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_cpow
import Theorems.hex_54.hex_ea.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_Gfn_slit
import Theorems.hex_25.hex_a4.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_hGs
import Theorems.hex_8a.hex_5f.Thm_Formalism_MainNotions_LevelRaisingOperators_Setup_log_deriv_gauge_wirtinger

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
open Formalism.FourierDecayAlt.R
namespace Formalism.MainNotions.LevelRaisingOperators.Setup
theorem _root_.solution (j : Fin (r + 1)) (s : ℂ) : ∃ K : S.Rg, IsMul K (fun x => s * S.kW j x * Gfn S.T S.T' x ^ s) ∧
    S.dW j * S.Gs s = S.Gs s * S.dW j + K :=
  ⟨_, (IsMul.fn (contDiffOn_Wc S.isOpen (S.hGs s) _ _ _)).congr
    (fun x hx => (S.log_deriv_gauge_wirtinger hx j).cpow (S.Gfn_slit hx) s), dd_fn S.isOpen (S.hGs s) _ _ _⟩
end Formalism.MainNotions.LevelRaisingOperators.Setup
