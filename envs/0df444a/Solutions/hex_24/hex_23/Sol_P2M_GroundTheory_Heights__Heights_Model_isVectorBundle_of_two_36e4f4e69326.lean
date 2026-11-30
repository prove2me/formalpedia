-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_isVectorBundle_of_two_36e4f4e69326
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:39.276437+00:00
-- url     : https://prove2.me/submissions/d5106ae2-5867-4f7b-83e7-7ceba4df2ff1

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
import Theorems.hex_66.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Model_IsBasisOn_of_iso_15fe1f0a6e57
import Theorems.hex_0a.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_of_iso_efcac834adba
import Theorems.hex_2c.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_pullback_of_isOpenImmersion_44cff00e867b
import Theorems.hex_d5.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadBundle_proof_97b6d71d1207
import Theorems.hex_74.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Model_VectorBundleLocal_proof_2d8029ffb5b5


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
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.Model
theorem _root_.solution {X : Scheme.{0}} {O₁ O₂ O : X.Opens} (h₁ : O₁ ≤ O) (h₂ : O₂ ≤ O)
    (hO : O ≤ O₁ ⊔ O₂) {F : (O : Scheme.{0}).Modules}
    (H₁ : IsVectorBundle ((Scheme.Modules.pullback (X.homOfLE h₁)).obj F))
    (H₂ : IsVectorBundle ((Scheme.Modules.pullback (X.homOfLE h₂)).obj F)) : IsVectorBundle F := by
  have key : ∀ {S : Scheme.{0}} (j : S ⟶ (O : Scheme.{0})) [IsOpenImmersion j],
      IsVectorBundle ((Scheme.Modules.pullback j).obj F) →
        IsVectorBundle ((Scheme.Modules.pullback j.opensRange.ι).obj F) := by
    intro S j _ H
    have e : j.isoOpensRange.inv ≫ j = j.opensRange.ι :=
      (Iso.inv_comp_eq _).2 (Scheme.Hom.isoOpensRange_hom_ι j).symm
    exact (H.pullback_of_isOpenImmersion j.isoOpensRange.inv).of_iso
      (pullbackCompIso e (Iso.refl _)).symm
  refine VectorBundleLocal.proof (O : Scheme.{0}) Bool
    (fun b => bif b then (X.homOfLE h₁).opensRange else (X.homOfLE h₂).opensRange) ?_ F ?_
  · rw [eq_top_iff]
    rintro x -
    rw [TopologicalSpace.Opens.mem_iSup]
    rcases hO x.2 with h | h
    · exact ⟨true, ⟨x.1, h⟩, Scheme.homOfLE_apply' h₁ x.1 h⟩
    · exact ⟨false, ⟨x.1, h⟩, Scheme.homOfLE_apply' h₂ x.1 h⟩
  · intro b
    cases b
    · exact key _ H₂
    · exact key _ H₁
end GroundTheory.Heights₂.Heights.Model
