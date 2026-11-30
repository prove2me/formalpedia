-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.integralInd2_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:59.064198+00:00
-- url     : https://prove2.me/submissions/1658cb03-c81e-4b90-8fc5-1e7c25c5f84e

import Mathlib
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Theorems.hex_8b.hex_eb.Thm_GroundTheory_Automorphic_GodementSection_integralInd_mem
import Theorems.hex_5f.hex_09.Thm_GroundTheory_Automorphic_Adele2_finiteTensor2_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution : integralInd2 K ∈ finiteSchwartzBruhat2 K :=
  finiteTensor2_mem fun _ ↦ integralInd_mem
end GroundTheory.Automorphic.GodementSection
