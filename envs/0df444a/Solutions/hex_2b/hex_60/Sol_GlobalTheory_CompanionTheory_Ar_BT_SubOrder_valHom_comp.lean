-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.SubOrder.valHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:36.060735+00:00
-- url     : https://prove2.me/submissions/3760797b-a408-4b0c-93c9-09f45230a3ed

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.SubOrder
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
theorem _root_.solution {B C : Type} [CommRing B] [CommRing C] {X : Scheme.{0}} (x : Spec (CommRingCat.of B) ⟶ X)
    {U : X.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ x ⁻¹ᵁ U) (φ : B →+* C)
    (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ x) ⁻¹ᵁ U) (s : Γ(X, U)) :
    valHom (Spec.map (CommRingCat.ofHom φ) ≫ x) U h' s = φ (valHom x U h s) := by
  have e1 := spec_valHom_fromSpec (Spec.map (CommRingCat.ofHom φ) ≫ x) hU h'
  have e2 := spec_valHom_fromSpec x hU h
  have : Spec.map (CommRingCat.ofHom (valHom (Spec.map (CommRingCat.ofHom φ) ≫ x) U h')) =
      Spec.map (CommRingCat.ofHom (φ.comp (valHom x U h))) := by
    rw [← cancel_mono hU.fromSpec, e1, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, e2]
  have := Spec.map_injective this
  have := congrArg (fun f => f.hom s) this
  simpa using this
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
