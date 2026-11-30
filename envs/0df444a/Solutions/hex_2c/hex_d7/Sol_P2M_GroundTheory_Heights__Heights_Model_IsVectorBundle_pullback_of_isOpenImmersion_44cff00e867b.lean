-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:24.953052+00:00
-- url     : https://prove2.me/submissions/00fb7496-a2e6-44aa-bd09-7e93c1fa7d28

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_90.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInside
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Theorems.hex_da.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_restrict_8f205dd7fca6
import Theorems.hex_66.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Model_IsBasisOn_of_iso_15fe1f0a6e57
import Theorems.hex_0a.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_of_iso_efcac834adba


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.Model
namespace IsVectorBundle
theorem _root_.solution {U Y : Scheme.{u}} (g : U ⟶ Y)
    [IsOpenImmersion g] {M : Y.Modules} (hM : IsVectorBundle M) :
    IsVectorBundle ((Scheme.Modules.pullback g).obj M) :=
  (hM.restrict g).of_iso ((Scheme.Modules.restrictFunctorIsoPullback g).app M)
end IsVectorBundle
end GroundTheory.Heights₂.Heights.Model
