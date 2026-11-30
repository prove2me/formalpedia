-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_IT_Del
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:16:22.766463+00:00
-- url     : https://prove2.me/submissions/fa3ea63d-270d-4033-95c9-ef661d38d234

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
import Theorems.hex_18.hex_c7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_xg
import Theorems.hex_5f.hex_fb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_columns_card
import Theorems.hex_fb.hex_0e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_integral
import Theorems.hex_63.hex_65.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_determinant_integral
import Theorems.hex_d4.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_det_mem_subalgebra_alt
import Theorems.hex_c6.hex_68.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_even_index
import Theorems.hex_8c.hex_5a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_of_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r)
local notation "PP" => MvPolynomial (TV n' k) (KK O)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {L₁ N₁ : ℕ} (hV : Fr.Valid L₁ N₁) (hn : Even n') (hrk : r ≤ k)
    {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (j : ℤ) :
    bc_IT Fr (subst p n' O w n' r g (Del p n' O Fr g j)) := by
  refine bc_IT_of_K w Fr (subst_integral w r hg (frame_determinant_integral Fr w g j)) ?_
  unfold Del minorI
  rw [dif_pos (first_columns_card hrk), AlgHom.map_det]
  refine det_mem_subalgebra_alt _ _ fun l i => ?_
  show subst p n' O w n' r g (twRow p n' O Fr g j l.val ((Ifirst r k).orderEmbOfFin (first_columns_card hrk) i)) ∈ _
  unfold twRow
  rw [map_pow, subst_xg w r hg hn _ (hV.2.2.2.2.1 j l.val l.2).2]
  refine pow_mem ?_ _
  have hb : ((Ifirst r k).orderEmbOfFin (first_columns_card hrk) i).val < r := by
    have := Finset.orderEmbOfFin_mem (Ifirst r k) (first_columns_card hrk) i
    have h2 : ∀ b ∈ Ifirst r k, b.val < r := fun b hb => (Finset.mem_filter.1 hb).2
    exact h2 _ this
  have hE := (posOf_even hn (Fr.fr j l.val)).2 (hV.2.2.2.2.1 j l.val l.2).2
  have hN : ¬ IsNormal r ((posOf n' (Fr.fr j l.val), (Ifirst r k).orderEmbOfFin (first_columns_card hrk) i) : TV n' k) := by
    rw [normal_variable_iff_even_index hE]; omega
  rw [newVar, if_neg hN]
  exact X_mem_supported.2 ⟨hN, (hV.2.2.2.2.1 j l.val l.2).1⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
