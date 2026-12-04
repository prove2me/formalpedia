-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.mem_MW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:06.611194+00:00
-- url     : https://prove2.me/submissions/c80dc6b7-a212-44cf-8692-f5cbbb339de2

import Definitions.hex_fb.hex_f6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrbPiSingleCast
import Definitions.hex_99.hex_63.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrcFockZeroRight
import Definitions.hex_be.hex_e5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_FsDivMem
import Definitions.hex_a1.hex_85.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LowerTriangularIntegral
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2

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
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (u : (rationalBlockModuleSetting p q w lam2).W) :
    u ∈ MW p q w lam2 ↔ (((u : VQ p q w lam2)) : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) ∈ LevZ p q w lam2 :=
  Iff.rfl
end Formalism.CohomologicalDescent.LR
