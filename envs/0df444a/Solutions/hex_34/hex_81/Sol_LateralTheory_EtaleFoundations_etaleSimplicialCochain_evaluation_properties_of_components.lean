-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etaleSimplicialCochain_evaluation_properties_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:50.223165+00:00
-- url     : https://prove2.me/submissions/791b6b20-c3c7-4f49-a1d2-38ec3c1d35df

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_d0.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainEvaluationPrecompSpaceMap
import Theorems.hex_b7.hex_1e.Thm_LateralTheory_EtaleFoundations_BasicPf_lin
import Theorems.hex_fb.hex_b1.Thm_LateralTheory_EtaleFoundations_BasicPf_cx
import Theorems.hex_a5.hex_c8.Thm_LateralTheory_EtaleFoundations_BasicPf_nat
import Theorems.hex_d1.hex_28.Thm_LateralTheory_EtaleFoundations_BasicPf_spc
import Theorems.hex_51.hex_d1.Thm_LateralTheory_EtaleFoundations_BasicPf_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : EtaleSimplicialCochainEvaluationProperties := by
  intro R _ E I n
  exact ⟨BasicPf.lin R, BasicPf.nat R, BasicPf.ext R, BasicPf.spc R, BasicPf.cx R⟩
end LateralTheory.EtaleFoundations
