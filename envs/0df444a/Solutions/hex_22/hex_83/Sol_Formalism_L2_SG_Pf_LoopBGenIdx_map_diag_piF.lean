-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBGenIdx.map_diag_piF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:40:27.650483+00:00
-- url     : https://prove2.me/submissions/3ce1b36f-8846-4ee9-a0df-3d3e6e22ad24

import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Definitions.hex_b8.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBGenIdx
import Theorems.hex_b5.hex_c3.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_mem_piF
import Theorems.hex_66.hex_e4.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_diagC_apply
import Theorems.hex_70.hex_14.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_mem_num_iff
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical nonZeroDivisors Pointwise
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBGenIdx
variable {E : Type} [Field E] [NumberField E] {e : ℕ}
namespace Formalism.L2.SG.Pf.LoopBGenIdx
theorem _root_.solution (J : Fin e → FractionalIdeal (𝓞 E)⁰ E) :
    (piF J).map (((diagC (fun j => algebraMap (𝓞 E) E ((J j).den : 𝓞 E)) fun j => den_ne (J j) :
        (Fin e → E) ≃ₗ[E] (Fin e → E)) : (Fin e → E) →ₗ[E] (Fin e → E)).restrictScalars (𝓞 E)) =
      piF (fun j => (((J j).num : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E)) := by
  ext y
  rw [Submodule.mem_map, mem_piF]
  constructor
  · rintro ⟨c, hc, rfl⟩ j
    exact (mem_num_iff _ _).2 ⟨c j, mem_piF.1 hc j, by
      rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, diagC_apply]⟩
  · intro hy
    choose c hc hcy using fun j => (mem_num_iff _ _).1 (hy j)
    refine ⟨c, mem_piF.2 hc, funext fun j => ?_⟩
    rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, diagC_apply, hcy]
end Formalism.L2.SG.Pf.LoopBGenIdx
