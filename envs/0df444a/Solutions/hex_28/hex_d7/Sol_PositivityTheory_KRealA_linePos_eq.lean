-- Prove2me | solution 1 for PositivityTheory.KRealA.linePos_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:05:20.907489+00:00
-- url     : https://prove2.me/submissions/706d5d7d-ef72-4b94-b22e-46f9db88fd53

import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_ed.hex_99.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_Tensor
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockQuot ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.KRealA
namespace PositivityTheory.KRealA
theorem _root_.solution {P Q R S : ℕ} : @FockH1Action.linePos P Q R S = @linePos P Q R S := by
  funext l
  rcases l with ⟨_ | _, _ | _⟩ <;> rfl
end PositivityTheory.KRealA
