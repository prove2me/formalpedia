-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.btOrder_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:56:53.972823+00:00
-- url     : https://prove2.me/submissions/b070dc9c-d854-4de7-b50a-5067185cf48b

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
import Theorems.hex_4d.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_exists_smul_mem_of_separates
import Theorems.hex_08.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_separates
import Theorems.hex_55.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_exists_emb
import Theorems.hex_d4.hex_1b.Thm_GlobalTheory_CompanionTheory_Relay_btOrder_isHopfOrder_noetherian
import Theorems.hex_a7.hex_b5.Thm_GlobalTheory_T_btOrder_embedding_open_immersion
import Theorems.hex_65.hex_08.Thm_GlobalTheory_T_btOrder_eq_of_hopf_embedding
import Theorems.hex_93.hex_51.Thm_GlobalTheory_T_btOrder_isHopfOrder_noetherian
import Theorems.hex_a9.hex_0c.Thm_GlobalTheory_T_existsUnique_btOrder_embedding
import Theorems.hex_09.hex_3f.Thm_GlobalTheory_T_hopf_order_scalar_extension
import Theorems.hex_ae.hex_0e.Thm_PositivityTheory_HtPt_Mh_exists_emb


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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BT
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → (∃ d : R, algebraMap R R' d ≠ 0 ∧ ∀ f : T → R, d • f ∈ Γ.btOrder ⊤) ∧ Γ'.btOrder ⊤ = extOrder (algebraMap R R') (Γ.btOrder ⊤) := by
  intro R _ _ _ _ T _ _ Γ R' _ _ _ Γ' F hbc
  have hH := GlobalTheory.T.btOrder_isHopfOrder_noetherian R T Γ
  obtain ⟨j, hj, -⟩ := GlobalTheory.T.existsUnique_btOrder_embedding R T Γ
  obtain ⟨hopen, hcov⟩ := GlobalTheory.T.btOrder_embedding_open_immersion R T Γ j hj
  have hd : ∃ d : R, algebraMap R R' d ≠ 0 ∧ ∀ f : T → R, d • f ∈ Γ.btOrder ⊤ :=
    BaseChangeOrder.exists_smul_mem_of_separates _ _ (BaseChangeOrder.separates hbc hj)
  refine ⟨hd, ?_⟩
  obtain ⟨hH', e, he⟩ := GlobalTheory.T.hopf_order_scalar_extension R T R' (Γ.btOrder ⊤) hH hd
  obtain ⟨j', hj', hopen', hcov'⟩ := BaseChangeOrder.exists_emb hbc hH hH' e he hj hopen hcov
  exact GlobalTheory.T.btOrder_eq_of_hopf_embedding R' T Γ' _ hH' j' hj' hopen' hcov'
end GlobalTheory.CompanionTheory.Ar.BT
