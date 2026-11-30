-- Prove2me | solution 1 for LateralTheory.E.NormPf.AICPf.norm_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:09:48.004991+00:00
-- url     : https://prove2.me/submissions/ed1687eb-0154-4d78-a4ee-9eba9baa4cd3

import Definitions.hex_6a.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_OpenPf
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Theorems.hex_6d.hex_ee.Thm_LateralTheory_E_NormPf_AICPf_normAIC_of
import Theorems.hex_3b.hex_86.Thm_LateralTheory_E_NormPf_FFPf_ffAlg
import Theorems.hex_48.hex_ff.Thm_LateralTheory_E_NormPf_Norm_of
import Theorems.hex_a4.hex_59.Thm_LateralTheory_E_NormPf_OpenPf_openNbhdIC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AICPf
namespace LateralTheory.E.NormPf.AICPf
theorem _root_.solution (ha : AffAIC) (hl : LocAIC) : LateralTheory.E.ChowCut.Norm :=
  Norm_of OpenPf.openNbhdIC FFPf.ffAlg (normAIC_of ha hl)
end LateralTheory.E.NormPf.AICPf
