-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.hw_rowHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:43:09.90774+00:00
-- url     : https://prove2.me/submissions/f5c32b28-a683-4152-8f32-2b904698d22d

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_3d.hex_c6.Thm_Formalism_CohomologicalDescent_LR_rowNu_self
import Theorems.hex_3b.hex_1b.Thm_Formalism_GradedWeylDivisibility_hwRowWeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution {r : ℕ} (ν : Fin r → ℕ) (hν : Antitone ν) :
    IsWeightedHomogeneous (rowW r r) (hw ℚ le_rfl ν) ν := by
  have h := hwRowWeight ℚ r r le_rfl ν hν
  rwa [rowNu_self] at h
end Formalism.CohomologicalDescent.LR
