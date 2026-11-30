-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseRealises_proof_972fc64f6d1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:12:46.074497+00:00
-- url     : https://prove2.me/submissions/eed74e53-2b36-4e0f-9e72-3718204c1bd7

import Mathlib
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_49.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistBundleToSubSystem
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_baseDeg_eq_6686f52d8faa
import Theorems.hex_66.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_oneBlock_comp_0af58fe1abe2
import Theorems.hex_f6.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistSys_secs_eq_secOver_12fb87ea09db
import Theorems.hex_97.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twistBundle_toSubSystem_c566e0110c12
import Theorems.hex_08.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twistSys_twist_twistSys_37653a5a4181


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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace BaseRealises
theorem _root_.solution : BaseRealises.Statement := by
  intro F _ K _ _ ι _ Ω _ _ y k₀ N e x hx hy b c
  rw [Kleiman.twistBundle_toSubSystem, Kleiman.twistSys_twist_twistSys, twistSys_secs_eq_secOver, ← add_smul,
    secOver_baseDeg_eq y k₀ hy, hx, secOver_oneBlock_comp]
end BaseRealises
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
