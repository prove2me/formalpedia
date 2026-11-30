-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.Funct.comp_mem_btOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:25:06.994343+00:00
-- url     : https://prove2.me/submissions/375fbea5-3ed4-4694-af62-50446b9bfe0f

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHom
import Theorems.hex_4f.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_BT_Funct_regularAt_pullback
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Funct
namespace GlobalTheory.CompanionTheory.Ar.BT.Funct
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (T' : Type) [CommGroup T'] [Finite T'] (Γ' : QFGroup R T') (a : Γ.G ⟶ Γ'.G) (α : T →* T'), (∀ t, Γ.pt t ≫ a = Γ'.pt (α t)) → ∀ f ∈ Γ'.btOrder ⊤, (fun t => f (α t)) ∈ Γ.btOrder ⊤ := by
  intro R _ _ T _ _ Γ T' _ _ Γ' a α ha f hf
  let Φ : (T' → R) →ₐ[R] (T → R) :=
    { toFun := fun f t => f (α t)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hle : Γ'.btOrder ⊤ ≤ (Γ.btOrder ⊤).comap Φ := by
    refine Algebra.adjoin_le fun f hf => ?_
    refine Algebra.subset_adjoin fun t g _ => ?_
    have h := regularAt_pullback Γ Γ' a α ha _ g (hf (α t) (a.left g) trivial)
    change Γ.RegularAt (fun x => algebraMap R (FractionRing R) (f (α (t * x)))) g
    simpa only [map_mul] using h
  exact hle hf
end GlobalTheory.CompanionTheory.Ar.BT.Funct
