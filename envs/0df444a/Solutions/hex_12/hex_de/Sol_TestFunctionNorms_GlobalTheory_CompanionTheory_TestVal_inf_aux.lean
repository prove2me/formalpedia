-- Prove2me | solution 1 for TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.inf_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:39.236399+00:00
-- url     : https://prove2.me/submissions/737981ab-97db-45bf-b869-4c96102f66da

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_6e.hex_bf.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_delta_cases
import Theorems.hex_10.hex_01.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_transport
import Theorems.hex_00.hex_7d.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_rhoVr_mul
import Theorems.hex_34.hex_ec.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_castVV
import Theorems.hex_c9.hex_1c.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_castVV_zero
import Theorems.hex_c2.hex_13.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_zero
import Theorems.hex_5f.hex_ae.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_topVal_eq
import Theorems.hex_f4.hex_e6.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_orth_inv
import Theorems.hex_90.hex_de.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_nrm_nonneg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TestFunctionNorms
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.CoefModel
open Formalism.UG
open scoped ComplexOrder
open TestFunctionNorms.GlobalTheory TestFunctionNorms.GlobalTheory.CompanionTheory TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
theorem _root_.solution {W : G.Weil} (S : GridChoice W Set.univ) (rp : ClassReps G) (σ : D.what₂.LL →+* ℂ) (c : G.ClPlus) (u : WtSp G)
    (x : FinPt G (.top 0)) :
    NrmLe _ σ (topVal S (rp.delta c u) x)
      (nrm (LaP G) (fun τ => (gramKd (emb D) (Xp G).gram τ).map σ) (mapVV σ _ u)) := by
  rw [topVal_eq]
  refine ⟨_, rfl, ?_⟩
  rcases delta_cases rp c u (finG (Xp G) x) with h0 | ⟨γ, k, hk, hx, e⟩
  · rw [h0]
    rw [castVV_zero, map_zero, map_zero, nrm_zero]
    exact nrm_nonneg σ _
  · rw [e, show rhoW G γ u = rhoVr (labLL D) (LaP G) γ.1 u from rfl, castVV_rhoVr_mul, nrm_castVV,
      nrm_transport (Xp G) _ σ _ (orth_inv S γ)]
end TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal
