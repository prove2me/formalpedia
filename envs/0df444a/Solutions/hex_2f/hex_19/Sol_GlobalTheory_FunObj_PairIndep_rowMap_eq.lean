-- Prove2me | solution 1 for GlobalTheory.FunObj.PairIndep.rowMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:40.854098+00:00
-- url     : https://prove2.me/submissions/f09c3f62-84a9-4e27-aff1-0abb859ada19

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_8b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaKernelSeriesUnique
import Definitions.hex_53.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearVanishOfProdVanishStatement
import Definitions.hex_4a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridKernelPairingIndependentOfExpansion
import Theorems.hex_cd.hex_ec.Thm_GlobalTheory_FunObj_PairIndep_gd_coe
import Theorems.hex_54.hex_2f.Thm_GlobalTheory_FunObj_PairIndep_rOp_coe
import Theorems.hex_75.hex_a3.Thm_GlobalTheory_FunObj_PairIndep_kkMap_eq_kLin
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.PairIndep
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable {W : G.Weil} {U : Set T}
namespace GlobalTheory.FunObj.PairIndep
theorem _root_.solution (S : GridChoice W U) (t : T) (e : AE D) (d : PureDat G t)
    (h : ∀ k, S.Z.vec (intersection_update_fsHerm_neg_one d k) = tOp W S.Z (pr D t k) e (intersection_update_fsHerm_neg_one d k).fn ∧ (intersection_update_fsHerm_neg_one d k).fn ∈ aSub S t e k)
    (y : ∀ i, FinPt G (.grid i D.R.m)) : S.rowMap d y = rowOf S t e (gd S t e d) y := by
  unfold GridChoice.rowMap rowOf
  refine congrArg (fun F => F ∘ₗ _) (chainTo_congr _ _ _ fun j hj => ?_)
  rw [dif_pos hj, dif_pos hj]
  obtain ⟨h1, h2⟩ := h (.inr ⟨j, hj⟩)
  exact kkMap_eq_kLin S.Z (d.2 ⟨j, hj⟩) (y j) (y (j + 1)) (rOp S t e (.inr ⟨j, hj⟩) (gd S t e d (.inr ⟨j, hj⟩)))
    (by rw [rOp_coe, gd_coe h2]; exact h1.symm)
end GlobalTheory.FunObj.PairIndep
