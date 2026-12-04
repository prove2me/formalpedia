-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.sign_mul_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:59:54.119234+00:00
-- url     : https://prove2.me/submissions/a042a313-17c6-4d9c-b44c-797cc7055548

import Mathlib
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BesselShellMomentBounds Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution {r q : ℕ} :
    (∏ b : Fin q, (-1 : D.host.E) ^ (r - (b : ℕ))) * star (∏ b : Fin q, (-1 : D.host.E) ^ (r - (b : ℕ))) = 1 := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun b _ => by rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow])
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
