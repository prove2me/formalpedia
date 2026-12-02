-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_pull_iff_b89c57f29891
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:15:53.47908+00:00
-- url     : https://prove2.me/submissions/faccf70c-f5c8-4377-aac7-8f76e2c86e27

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_2f.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullSectionOn_sum_res_8f1f77e2d00f
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res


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
theorem _root_.solution (j : Y ⟶ Z) [IsOpenImmersion j] (N : Z.Modules) {O : Z.Opens}
    (hO : O ≤ j.opensRange) {n : ℕ} (t : Fin n → Γ(N, O)) :
    IsBasisOn ((Scheme.Modules.pullback j).obj N) (j ⁻¹ᵁ O) (fun i => pullSectionOn j N O (t i)) ↔
      IsBasisOn N O t := by
  have key : ∀ (V : Z.Opens) (h : V ≤ O),
      Function.Bijective (fun r : Fin n → Γ(Y, j ⁻¹ᵁ V) =>
        ∑ i, r i • (((Scheme.Modules.pullback j).obj N).presheaf.map
          (homOfLE ((Opens.map j.base).monotone h)).op).hom (pullSectionOn j N O (t i))) ↔
      Function.Bijective (fun r : Fin n → Γ(Z, V) =>
        ∑ i, r i • (N.presheaf.map (homOfLE h).op).hom (t i)) := by
    intro V h
    have hV : V ≤ j.opensRange := h.trans hO
    have b1 : Function.Bijective (fun (r : Fin n → Γ(Z, V)) (i : Fin n) => (j.app V).hom (r i)) := by
      have := Scheme.Hom.isIso_app j V hV
      exact (Equiv.piCongrRight fun _ =>
        Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso (j.app V))).bijective
    have b2 : Function.Bijective (pullSectionOn j N V) := pullbackUnitApp_bijective j N hV
    have comm : (fun r : Fin n → Γ(Y, j ⁻¹ᵁ V) =>
        ∑ i, r i • (((Scheme.Modules.pullback j).obj N).presheaf.map
          (homOfLE ((Opens.map j.base).monotone h)).op).hom (pullSectionOn j N O (t i))) ∘
          (fun (r : Fin n → Γ(Z, V)) (i : Fin n) => (j.app V).hom (r i)) =
        pullSectionOn j N V ∘
          (fun r : Fin n → Γ(Z, V) => ∑ i, r i • (N.presheaf.map (homOfLE h).op).hom (t i)) := by
      funext r
      exact (pullSectionOn_sum_res j N h t r).symm
    constructor
    · intro hl
      have := hl.comp b1
      rw [comm] at this
      exact (Function.Bijective.of_comp_iff' b2 _).1 this
    · intro hr
      have := b2.comp hr
      rw [← comm] at this
      exact (Function.Bijective.of_comp_iff _ b1).1 this
  constructor
  · intro hb V h
    exact (key V h).1 (hb (j ⁻¹ᵁ V) ((Opens.map j.base).monotone h))
  · intro hb V' h'
    obtain ⟨V, hVO, rfl⟩ : ∃ V, V ≤ O ∧ V' = j ⁻¹ᵁ V :=
      ⟨j ''ᵁ V', (j.image_mono h').trans (j.image_preimage_le O), (j.preimage_image_eq V').symm⟩
    exact (key V hVO).2 (hb V hVO)
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
