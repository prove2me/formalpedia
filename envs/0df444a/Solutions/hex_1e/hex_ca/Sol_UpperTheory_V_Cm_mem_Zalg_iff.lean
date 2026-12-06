-- Prove2me | solution 1 for UpperTheory.V.Cm.mem_Zalg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:07:21.560182+00:00
-- url     : https://prove2.me/submissions/4b6d760c-6888-4bd8-8b5e-984ea1d1d98b

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
import Theorems.hex_c5.hex_01.Thm_UpperTheory_V_Cm_uC_tmul
import Theorems.hex_29.hex_d5.Thm_UpperTheory_V_Cm_Zalg_eq_map
import Theorems.hex_84.hex_2c.Thm_UpperTheory_V_Cm_exists_re_im_center
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_Cm_uTC_mem_Zalg
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution {z : Module.End ℂ (Sm E a)} : z ∈ Zalg E a ↔
    ∃ p ∈ (isExpLieAlgebra E a).centerU, ∃ q ∈ (isExpLieAlgebra E a).centerU,
      z = uTC E a p + Complex.I • uTC E a q := by
  constructor
  · rw [Zalg_eq_map]
    rintro ⟨w, hw, rfl⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := exists_re_im_center hw
    exact ⟨p, hp, q, hq, (map_add (uC E a) _ _).trans (by rw [uC_tmul, uC_tmul, one_smul])⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact add_mem (uTC_mem_Zalg hp) (Subalgebra.smul_mem _ (uTC_mem_Zalg hq) _)
end UpperTheory.V.Cm
