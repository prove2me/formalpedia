-- Prove2me | solution 1 for CompanionTheory.D.gk.Br.LIC.continuous_infGL_toUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:10:35.858736+00:00
-- url     : https://prove2.me/submissions/9faa5721-73e5-4fa0-a8e3-604df1cd5c0c

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_ce.hex_21.Def_Development_WeilBound_HeckeVectors_SmoothVectors_ContinuousUnits_LocInCompT
import Theorems.hex_71.hex_05.Thm_CompanionTheory_D_gk_Br_LIC_continuous_infGL
import Theorems.hex_bf.hex_69.Thm_CompanionTheory_D_gk_Br_LIC_continuous_toUnits_Kinf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open GlobalTheory.CuspRep
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Br CompanionTheory.D.gk.Br.LIC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace CompanionTheory.D.gk.Br.LIC
theorem _root_.solution [IsTotallyComplex E] :
    Continuous fun k : Kinf E a => infGL E a (Unitary.toUnits k) :=
  continuous_infGL.comp continuous_toUnits_Kinf
end CompanionTheory.D.gk.Br.LIC
