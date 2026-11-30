-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_coeff_normDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:25.893859+00:00
-- url     : https://prove2.me/submissions/09866aa4-c520-4bf5-92ac-a6b1025c430d

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_7b.hex_db.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_exists_map_of_inWj0
import Theorems.hex_d7.hex_16.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_add
import Theorems.hex_95.hex_c6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_mul
import Theorems.hex_33.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_C
import Theorems.hex_2a.hex_89.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_subst_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (r : ℕ) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g)
    {F : MvPolynomial (TV n' k) (KK O)} (hF : InA F) : bx_Gr w r (subst p n' O w n' r g F) := by
  obtain ⟨h, rfl, -⟩ := exists_map_of_inWj0 ((inA_iff_inWj0 (w := w) F).1 hF)
  clear hF
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [map_C]
    have : subst p n' O w n' r g (C (algebraMap O (KK O) a)) = C (algebraMap O (KK O) a) := by
      unfold subst; exact (liftSubst p n' O w r (LLT n') g).commutes _
    rw [this]; exact bx_Gr_C a
  | add a b ha hb => rw [map_add, map_add]; exact bx_Gr_add ha hb
  | mul_X a v ha => rw [map_mul, map_X, map_mul]; exact bx_Gr_mul ha (bx_Gr_subst_X w r hg v)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
