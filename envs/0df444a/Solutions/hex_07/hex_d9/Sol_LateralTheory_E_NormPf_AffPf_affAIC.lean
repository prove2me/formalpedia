-- Prove2me | solution 1 for LateralTheory.E.NormPf.AffPf.affAIC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:54.278928+00:00
-- url     : https://prove2.me/submissions/54076f08-2659-46e2-b4ba-52fa31e27ded

import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Definitions.hex_91.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AicSubsingleton
import Theorems.hex_84.hex_45.Thm_LateralTheory_E_NormPf_AffPf_aic_intClosure
import Theorems.hex_87.hex_11.Thm_LateralTheory_E_NormPf_AffPf_aic_specK
import Theorems.hex_92.hex_1c.Thm_LateralTheory_E_NormPf_OpenPf_aic_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AffPf
namespace LateralTheory.E.NormPf.AffPf
theorem _root_.solution : AICPf.AffAIC := by
  intro K _ _ W g _ _ U hU
  let := (g.app U).hom.toAlgebra
  exact OpenPf.aic_of_equiv (g.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv
    (aic_intClosure (aic_specK K _))
end LateralTheory.E.NormPf.AffPf
