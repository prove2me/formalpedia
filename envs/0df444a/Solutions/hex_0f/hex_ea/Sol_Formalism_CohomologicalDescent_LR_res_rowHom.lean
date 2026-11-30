-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.res_rowHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:23:07.098154+00:00
-- url     : https://prove2.me/submissions/b66b5d4d-2135-43f0-80ff-a767b5c5073c

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_c1.hex_d4.Def_Formalism_PieriBlockIdeals_StatementLD
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_fb.hex_f6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrbPiSingleCast
import Theorems.hex_fb.hex_2a.Thm_Formalism_CohomologicalDescent_LR_lrb_aeval_hom
import Theorems.hex_c7.hex_41.Thm_Formalism_CohomologicalDescent_LR_lrb_proj
import Theorems.hex_3d.hex_0b.Thm_Formalism_CohomologicalDescent_LR_lrb_var_row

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
open Formalism.GradedWeylDivisibility
variable (R : Type*) [CommRing R] (p q : ℕ)
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (μ : Fin (p + q) → ℕ) (f : MvPolynomial (Fin (p + q) × Fin (p + q)) R)
    (hf : IsWeightedHomogeneous (rowW (p + q) (p + q)) f μ) :
    IsWeightedHomogeneous (rowW q q) (res R p q f) (fun b => μ (Fin.natAdd p b)) :=
  lrb_aeval_hom R (rowW q q) (resVar R p q) _ (lrb_var_row R p q) f _ (lrb_proj R (lrbPi p q) _ f μ hf)
end Formalism.CohomologicalDescent.LR
