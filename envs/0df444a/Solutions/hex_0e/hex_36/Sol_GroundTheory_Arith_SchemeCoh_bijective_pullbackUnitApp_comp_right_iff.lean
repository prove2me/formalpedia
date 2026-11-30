-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.bijective_pullbackUnitApp_comp_right_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:58:20.209111+00:00
-- url     : https://prove2.me/submissions/db403b52-5365-4cc5-8ed7-8204cac77a96

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {V T U : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (g : V ⟶ T) (h : T ⟶ U) [IsOpenImmersion h]
    (N : U.Modules) (O : U.Opens) (hO : O ≤ h.opensRange) :
    Function.Bijective (Etale.pullbackUnitApp (g ≫ h) N O) ↔
      Function.Bijective (Etale.pullbackUnitApp g ((Scheme.Modules.pullback h).obj N) (h ⁻¹ᵁ O)) := by
  have hc := ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackComp g h).inv.app N).app ((g ≫ h) ⁻¹ᵁ O))
  have hh := Etale.pullbackUnitApp_bijective h N hO
  have e : ⇑(ConcreteCategory.hom
      (((Scheme.Modules.pullbackComp g h).inv.app N).app ((g ≫ h) ⁻¹ᵁ O))) ∘
        ⇑(Etale.pullbackUnitApp (g ≫ h) N O) =
      ⇑(Etale.pullbackUnitApp g _ (h ⁻¹ᵁ O)) ∘ ⇑(Etale.pullbackUnitApp h N O) :=
    funext (Etale.pullbackUnitApp_comp g h N O)
  rw [← Function.Bijective.of_comp_iff' hc, e]
  exact Function.Bijective.of_comp_iff _ hh
end GroundTheory.Arith.SchemeCoh
