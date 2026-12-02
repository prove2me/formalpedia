-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_pull_comp_28b8d8e69aac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:14:31.571232+00:00
-- url     : https://prove2.me/submissions/d152ab91-273b-4ffe-aa65-fa7d3e6d0240

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res
import Theorems.hex_5a.hex_68.Thm_GroundTheory_Arith_SchemeCoh_FiniteH_of_iso
import Theorems.hex_5a.hex_81.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_of_iso
import Theorems.hex_b0.hex_41.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_of_iso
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
variable {S T Y Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution (c : S ⟶ Y) (d : Y ⟶ Z) (N : Z.Modules) (O : Z.Opens) {n : ℕ}
    (t : Fin n → Γ(N, O))
    (h : IsBasisOn ((Scheme.Modules.pullback (c ≫ d)).obj N) ((c ≫ d) ⁻¹ᵁ O)
      (fun i => pullSectionOn (c ≫ d) N O (t i))) :
    IsBasisOn ((Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback d).obj N))
      (c ⁻¹ᵁ (d ⁻¹ᵁ O)) (fun i => pullSectionOn c _ (d ⁻¹ᵁ O) (pullSectionOn d N O (t i))) := by
  have h2 := h.of_iso ((Scheme.Modules.pullbackComp c d).app N).symm
  have e : (fun i => pullSectionOn c _ (d ⁻¹ᵁ O) (pullSectionOn d N O (t i))) =
      (fun i => ((((Scheme.Modules.pullbackComp c d).app N).symm.hom.app ((c ≫ d) ⁻¹ᵁ O)).hom
        (pullSectionOn (c ≫ d) N O (t i)))) :=
    funext fun i => (pullbackUnitApp_comp c d N O (t i)).symm
  rw [e]
  exact h2
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
