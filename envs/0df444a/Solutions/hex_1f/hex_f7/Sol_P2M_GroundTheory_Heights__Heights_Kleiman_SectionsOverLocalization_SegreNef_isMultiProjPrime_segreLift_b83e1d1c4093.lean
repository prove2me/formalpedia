-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_isMultiProjPrime_segreLift_b83e1d1c4093
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:25.363776+00:00
-- url     : https://prove2.me/submissions/850602b2-f6e7-4cd5-8dbb-3f68a9546094

import Mathlib
import Definitions.hex_af.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailFurther
import Definitions.hex_ae.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideRest
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_b1.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreFibresNef
import Definitions.hex_e6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreInclWeightedHomogeneousComponent
import Definitions.hex_ce.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftMapMap
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
import Theorems.hex_1d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_genPt_block_ne_zero_7575d18af8c9
import Theorems.hex_44.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_segreJoin_block_ne_zero_278fbc71f725
import Theorems.hex_ad.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_segreLift_eq_mIdealOver_4eb6b51d42d3
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69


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
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNef
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNef
theorem _root_.solution (W : Ideal (MRing ι F)) (hW : IsMultiProjPrime W) :
    IsMultiProjPrime (segreLift ι F W) := by
  have := hW.isPrime
  rw [segreLift_eq_mIdealOver W hW]
  exact isMultiProjPrime_mIdealOver _ (segreJoin_block_ne_zero _ (genPt_block_ne_zero W hW))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNef
