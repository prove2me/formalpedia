-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelMulSecs_of_powRealises_c3306b168464
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:02.686143+00:00
-- url     : https://prove2.me/submissions/be1c7c51-d3c2-46e9-ac85-4fb594b92d78

import Mathlib
import Definitions.hex_3b.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherTail
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_f7.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfPowRealises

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelMulSecs
theorem _root_.solution (h : PowRealises.Statement) : ModelMulSecs.Statement :=
  fun F _ K _ _ ι _ Ω _ _ y k₀ N e hmod β Q hQ p j => h F K ι Ω y k₀ N e _ rfl hmod Q β hQ p j
end ModelMulSecs
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
