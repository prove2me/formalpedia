-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restPairTop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:12:01.826905+00:00
-- url     : https://prove2.me/submissions/b1403e0b-d161-45a6-a15d-e12725e6dac2

import Definitions.hex_7f.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoTopStepOfPair
import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Theorems.hex_26.hex_22.Thm_Formalism_MainNotions_TestSideCounting_pairAt_of_tsop
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_G_Model_dual_edge
import Theorems.hex_c9.hex_08.Thm_Formalism_MainNotions_Pf14_restW_dom
import Theorems.hex_dd.hex_4a.Thm_Formalism_MainNotions_TestSideCounting_topW_dom
import Theorems.hex_ae.hex_ed.Thm_Formalism_MainNotions_TestSideCounting_topW_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) (hsz : RestSize)
    (hon : OntoAll) : RestPairTop D CLa Ck Crk Cdeg := by
  intro hA
  obtain ⟨C₂, hC2, h2⟩ := hop hA
  obtain ⟨CK, C₃, hCK, hC3, h3⟩ := hsz
  refine ⟨CK, max C₂ C₃, hCK, lt_of_lt_of_le hC2 (le_max_left _ _), ?_⟩
  intro C hC p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H φ hφ
    e he htgt hm g hhm hg hbasis Θ hΘ
  have hkr : orbitWindowCount r de h x + 2 * r ≤ (m + 1) - r := H.2.2.2.2.2.2.2.1
  have hr2 : 2 ≤ r := H.2.1
  have hdom : IsDominant lam0 := H.2.2.2.2.1.2.1
  exact pairAt_of_tsop TT (dT TT lam0) _ _ c0 _ e he Θ
    (h3 C (le_trans (le_max_right _ _) hC) p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar H)
    (hon p n' W Qq O Kf ι σ j w hSet.1 m r (dT TT lam0) _ _ (topW_lam TT lam0)
      (topW_dom TT (restW_dom (by omega) TT lam0 hdom)) e.dual (Formalism.L2.G.Model.dual_edge hSet.1 m r e he).1)
    (h2 C (le_trans (le_max_left _ _) hC) p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H
      φ hφ e he htgt hm g hhm hg hbasis Θ hΘ)
end Formalism.MainNotions.TestSideCounting
