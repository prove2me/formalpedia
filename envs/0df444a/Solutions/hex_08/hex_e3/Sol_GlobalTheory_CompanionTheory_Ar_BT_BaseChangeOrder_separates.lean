-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.separates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:33:32.52316+00:00
-- url     : https://prove2.me/submissions/86dfd1d1-5db6-4e9b-8b95-608476f3df02

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_ba.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfHopfEmbeddingStatement
import Definitions.hex_d7.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueBtOrderEmbeddingStatement
import Definitions.hex_26.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenImmersionStatement
import Definitions.hex_7d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderScalarExtensionStatement
import Definitions.hex_34.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherianStatement
import Definitions.hex_62.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderBaseChangeGeneric
import Theorems.hex_0b.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_transl_apply
import Theorems.hex_ec.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_pt_comp_emb
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7


attribute [local simp] GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.transl_apply

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
variable [IsDomain R] {R' : Type} [CommRing R'] [IsDomain R'] [Algebra R R']
namespace GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
theorem _root_.solution {Γ : QFGroup R T} {Γ' : QFGroup R' T} {F : Γ'.G.left ⟶ Γ.G.left}
    (hbc : Γ'.IsBaseChange Γ (algebraMap R R') F) {A : Subalgebra R (T → R)}
    {j : Γ.G.left ⟶ Spec (CommRingCat.of A)} (hj : Γ.IsEmb A j) [Mono j] (s t : T) (hst : s ≠ t) :
    ∃ a ∈ A, algebraMap R R' (a s) ≠ algebraMap R R' (a t) := by
  by_contra hcon
  push_neg at hcon
  apply hst
  have e : (Γ'.pt s).left ≫ F ≫ j = (Γ'.pt t).left ≫ F ≫ j := by
    rw [pt_comp_emb hbc hj, pt_comp_emb hbc hj]
    congr 2
    ext a
    simp only [RingHom.comp_apply]
    exact congrArg _ (hcon a.1 a.2)
  have e' : (Γ'.pt s).left ≫ F = (Γ'.pt t).left ≫ F := by
    rw [← cancel_mono j]
    simpa only [Category.assoc] using e
  have e'' : (Γ'.pt s).left = (Γ'.pt t).left := by
    apply hbc.cart.hom_ext e'
    rw [Over.w, Over.w]
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of (FractionRing R'))) := inferInstance
  exact Γ'.pt_inj s t x x (by rw [e''])
end GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
