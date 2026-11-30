-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.genericPoint_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:16:28.361384+00:00
-- url     : https://prove2.me/submissions/15ef17d1-89c4-4258-88eb-a6aa311259d1

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_d2.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompat
import Theorems.hex_db.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_BT_genericBaseChange_ringHom_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
namespace GlobalTheory.CompanionTheory.Ar.BT
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → ∀ κ : FractionRing R →+* FractionRing R', κ.comp (algebraMap R _) = (algebraMap R' _).comp (algebraMap R R') → ∀ t, (Γ'.pt t).left ≫ F = Spec.map (CommRingCat.ofHom κ) ≫ (Γ.pt t).left := by
  intro R _ _ T _ _ Γ R' _ _ _ Γ' F hF κ hκ t
  obtain ⟨B, _, i, j, j', σ, hj, hji, hj'i, -, hσ, hσ'⟩ := hF.pts
  have hjj : j' = κ.comp j := genericBaseChange_ringHom_eq i j j' κ hκ hj hji hj'i
  rw [← hσ' t, ← hσ t, hjj, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
end GlobalTheory.CompanionTheory.Ar.BT
