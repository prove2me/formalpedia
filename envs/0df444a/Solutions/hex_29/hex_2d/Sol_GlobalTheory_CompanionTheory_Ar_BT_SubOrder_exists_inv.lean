-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.SubOrder.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:53:51.888328+00:00
-- url     : https://prove2.me/submissions/6119f108-525f-4d26-8291-57f43957932e

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_apply
import Theorems.hex_2b.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_comp
import Theorems.hex_9e.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_congr
import Theorems.hex_0f.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_fromSpec_mem
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_BT_RegDenom_valHom_apply
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_27.hex_fa.Thm_PositivityTheory_HtPt_Unc_valHom_apply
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
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable {Γ : QFGroup R T} {U : Γ.G.left.Opens} {hU : IsAffineOpen U}
variable [Algebra R Γ(Γ.G.left, U)]
  (hρ : hU.fromSpec ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R Γ(Γ.G.left, U))))
include hρ
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
theorem _root_.solution (hF : Γ.IsFinOpenSub U) (s : Γ(Γ.G.left, U)) :
    ∃ c : Γ(Γ.G.left, U), ∀ (a : T) (ha : ⊤ ≤ (Γ.pt a).left ⁻¹ᵁ U) (ha' : ⊤ ≤ (Γ.pt a⁻¹).left ⁻¹ᵁ U),
      valAt (Γ.pt a⁻¹).left U ha' s = valAlg hρ a ha c := by
  let B := Γ(Γ.G.left, U)
  let Q : Over (Spec (CommRingCat.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  let x : Q ⟶ Γ.G := Over.homMk hU.fromSpec hρ
  have hx : ∀ z, x.left z ∈ U := fun z => fromSpec_mem hU _
  have hm := hF.inv Q x hx
  refine ⟨valHom (x⁻¹).left U ((top_le_iff_mem _ _).2 hm) s, ?_⟩
  intro a ha ha'
  let φ : B →+* FractionRing R := (valAlg hρ a ha).toRingHom
  let w : genPt R ⟶ Q := Over.homMk (Spec.map (CommRingCat.ofHom φ)) (by
    simp only [Q, Over.mk_hom, genPt]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    simp [φ])
  have hwx : w ≫ x = Γ.pt a := by
    apply Over.OverMorphism.ext
    exact spec_valHom_fromSpec _ hU ha
  have hw : w ≫ x⁻¹ = Γ.pt a⁻¹ := by
    rw [GrpObj.comp_inv, hwx, map_inv]
  have e : (Γ.pt a⁻¹).left = Spec.map (CommRingCat.ofHom φ) ≫ (x⁻¹).left := by
    rw [← hw]; rfl
  have h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ (x⁻¹).left) ⁻¹ᵁ U := e ▸ ha'
  rw [← valHom_apply, valHom_congr e U ha' h',
    valHom_comp (x⁻¹).left hU ((top_le_iff_mem _ _).2 hm) φ h' s]
  rfl
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
