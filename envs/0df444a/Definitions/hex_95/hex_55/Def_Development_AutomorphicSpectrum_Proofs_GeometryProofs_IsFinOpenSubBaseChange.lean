-- Prove2me | Definitions.hex_95.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:42.462127+00:00
-- url     : https://prove2.me/theorems/9555a112-adcc-5c3b-8869-668bf8ad2da1
-- title:
--   Is Fin Open Sub Base Change
-- statement:
--   Definitions and structural lemmas for Is Fin Open Sub Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsFinOpenSubBaseChange.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BT.PullSub
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T)
  {R' : Type} [CommRing R'] [IsDomain R'] (Γ' : QFGroup R' T) (φ : R →+* R')
  (F : Γ'.G.left ⟶ Γ.G.left)
def pushPt (hw : F ≫ Γ.G.hom = Γ'.G.hom ≫ Spec.map (CommRingCat.ofHom φ))
    {S : Over (Spec (CommRingCat.of R'))} (x : S ⟶ Γ'.G) :
    Over.mk (S.hom ≫ Spec.map (CommRingCat.ofHom φ)) ⟶ Γ.G :=
  Over.homMk (x.left ≫ F) (by
    have hx : x.left ≫ Γ'.G.hom = S.hom := Over.w x
    simp only [Over.mk_hom, Category.assoc, hw]
    rw [← Category.assoc, hx])
variable {Γ Γ' φ F}
end GlobalTheory.CompanionTheory.Ar.BT.PullSub


