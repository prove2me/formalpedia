-- Prove2me | Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:35:11.642677+00:00
-- url     : https://prove2.me/theorems/5b91d338-1763-5035-af28-08f15c3ea9b7
-- title:
--   Finite Open Hopf Order
-- statement:
--   Definitions and structural lemmas for Finite Open Hopf Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenHopfOrder.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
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
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
noncomputable def valHom {B : Type} [CommRing B] {X : Scheme.{0}} (x : Spec (CommRingCat.of B) ⟶ X) (U : X.Opens)
    (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* B :=
  (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.comp (x.appLE U ⊤ h).hom
theorem spec_valHom_fromSpec {B : Type} [CommRing B] {X : Scheme.{0}} (x : Spec (CommRingCat.of B) ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    Spec.map (CommRingCat.ofHom (valHom x U h)) ≫ hU.fromSpec = x := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec x hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  have : CommRingCat.ofHom (valHom x U h) = x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom := rfl
  rw [this, Spec.map_comp, Category.assoc, e, ← Category.assoc, ← Spec.map_comp]
  simp
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
theorem top_le_iff_mem {X Y : Scheme.{0}} (x : Y ⟶ X) (U : X.Opens) : ⊤ ≤ x ⁻¹ᵁ U ↔ ∀ z, x z ∈ U :=
  ⟨fun h z => h (Set.mem_univ z), fun h z _ => h z⟩
def subH (Γ : QFGroup R T) {U : Γ.G.left.Opens} (hF : Γ.IsFinOpenSub U) : Subgroup T where
  carrier := {t | ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, top_le_iff_mem] at *
    have := hF.mul _ (Γ.pt a) (Γ.pt b) ha hb
    rwa [← map_mul] at this
  one_mem' := by
    simp only [Set.mem_ofPred_eq, top_le_iff_mem] at *
    intro z
    rw [map_one, Hom.one_def]
    simpa using hF.one _
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, top_le_iff_mem] at *
    have := hF.inv _ (Γ.pt a) ha
    rwa [← map_inv] at this
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
section sec
variable (Γ : QFGroup R T) {U : Γ.G.left.Opens} (hU : IsAffineOpen U)
noncomputable def secRho : R →+* Γ(Γ.G.left, U) :=
  (Spec.preimage (hU.fromSpec ≫ Γ.G.hom)).hom
variable {Γ hU}
variable [Algebra R Γ(Γ.G.left, U)]
  (hρ : hU.fromSpec ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R Γ(Γ.G.left, U))))
include hρ
theorem val_algebraMap (t : T) (h : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U) (r : R) :
    valHom (Γ.pt t).left U h (algebraMap R _ r) = algebraMap R (FractionRing R) r := by
  have e1 := spec_valHom_fromSpec (Γ.pt t).left hU h
  have e2 : (Γ.pt t).left ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) :=
    Over.w (Γ.pt t)
  rw [← e1, Category.assoc, hρ, ← Spec.map_comp] at e2
  have := congrArg (fun f => f.hom r) (Spec.map_injective e2)
  simpa using this
noncomputable def valAlg (t : T) (h : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U) : Γ(Γ.G.left, U) →ₐ[R] FractionRing R :=
  { valHom (Γ.pt t).left U h with commutes' := val_algebraMap hρ t h }
end sec
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
section sec
variable {Γ : QFGroup R T} {U : Γ.G.left.Opens} {hU : IsAffineOpen U}
variable [Algebra R Γ(Γ.G.left, U)]
  (hρ : hU.fromSpec ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R Γ(Γ.G.left, U))))
include hρ
end sec
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder


