-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionSame_proof_9ba03fab7412
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:43:53.965134+00:00
-- url     : https://prove2.me/submissions/bd850c69-4942-4a21-9cde-776632777ad7

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
import Theorems.hex_f2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_resEquiv_8da9cecd427e
import Theorems.hex_1d.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_image_resImage_d20312fc37e6
import Theorems.hex_41.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_modVec_4c2f3764ee9f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace RestrictionSame
theorem _root_.solution (h : RestrictionPointsAll.Statement) : RestrictionSame.Statement := by
  intro S _ K _ ι K' ι' Ω _ _ y y' hyy' c p _ hc c' p' _ hc' hloc
  obtain ⟨φ, hφ⟩ := exists_resEquiv y y' c p c' p' hloc
  have himg := image_resImage y y' c p c' p' hloc φ hφ
  exact ⟨φ, fun z _ hz => himg z hz, sameModel_modVec h y y' hyy' c p hc c' p' hc' hloc φ himg⟩
end RestrictionSame
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
