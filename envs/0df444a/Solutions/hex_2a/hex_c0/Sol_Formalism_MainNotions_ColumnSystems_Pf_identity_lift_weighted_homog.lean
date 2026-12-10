-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.identity_lift_weighted_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:36.70402+00:00
-- url     : https://prove2.me/submissions/c56e21ec-fc6e-45a3-9003-826b34267907

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_7d.hex_88.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (w : O) {wt : VarH X → ℕ} {n : ℕ} {P : RHH O X} (h : IsWeightedHomogeneous wt P n) :
    IsWeightedHomogeneous wt (lift1 X O w P) n := by
  rw [identity_lift_eq_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  exact isWeightedHomogeneous_monomial wt m _ (h (MvPolynomial.mem_support_iff.1 hm))
end Formalism.MainNotions.ColumnSystems.Pf
