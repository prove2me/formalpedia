-- Prove2me | Definitions.hex_f7.hex_67.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSelectedBudgets
-- name    : WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSelectedBudgets
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T16:44:16.027056+00:00
-- url     : https://prove2.me/theorems/f76791a5-9dcf-4bb3-9282-c5c07205bbf0
-- title:
--   TernaryArenaSelectedBudgets
-- statement:
--   Definitions and structural lemmas for TernaryArenaSelectedBudgets, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryArenaSelectedBudgets.lean

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_e1.hex_91.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaFamilyBudget
import Definitions.hex_92.hex_77.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaPrefixInitial
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_b6.hex_7d.Thm_ThreeSum_LightTernaryCountFrontend_rows
import Theorems.hex_00.hex_0d.Thm_ThreeSum_LightTernarySourceCountHost_Reads_update
import Theorems.hex_d6.hex_fb.Thm_ThreeSum_TernarySourceExecutionFactory_Ready_run
import Theorems.hex_11.hex_b3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_b4.hex_9a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_rows
import Theorems.hex_dc.hex_ff.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalControllerFactory_Candidate_run
import Theorems.hex_a4.hex_89.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalControllerFactory_SpanGuard_run
import Theorems.hex_3b.hex_bd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalControllerFactory_run
import Theorems.hex_29.hex_f8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalSeedScoreFactory_Ready_run
import Theorems.hex_82.hex_4b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalTensorFactory_Ready_run
import Theorems.hex_0c.hex_bc.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedSourceCountHost_Reads_update
import Theorems.hex_9c.hex_89.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedCountExecutionFactory_Ready_run
import Theorems.hex_df.hex_5d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedSourceCountExecutionFactory_Ready_run
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightTernaryCountFrontend.rows
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.row
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedCountFrontend.rows


set_option autoImplicit false
namespace WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
namespace ThreeSum.WeightedGlobalArenaSelectedBudgets
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCoverLocal
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaBudgetExistence WeightedGlobalArenaFamilyBudget
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
variable {p m F N : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
structure State (A : Inputs) where
  row : ℕ→(Fin (A.J+2)→ZMod p)→ₗ[ZMod p] ZMod p
  rows : List (Fin A.J→ZMod p)
def initial (A : Inputs) : State (p := p) A := ⟨0,[]⟩
variable (maps : Fin F→Weight m p) (τ cap U V scoreBound : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs) (b K n U0 : ℕ)
    (e : (E×E)≃Fin N) (ℓ : E→ₗ[ZMod p] ZMod p)
    (L R O : ℕ→ℕ→ℤ) (catalog : ℕ→ℕ→ℕ→ℕ)
def candidates (j : ℕ) (s : State (p := p) A) :=
  family maps τ cap U V scoreBound Q I A j b e ℓ s.row L R O s.rows (catalog j)
def chosen (j : ℕ) (s : State (p := p) A) : ℕ :=
  LightTernaryRowSelector.pick
    (budgetGood (candidates maps τ cap U V scoreBound Q I A b e ℓ L R O catalog j s) p m F j K n U0) N-1
def step (j : ℕ) (s : State (p := p) A) : State (p := p) A :=
  let seed := seedAt e (chosen maps τ cap U V scoreBound Q I A b K n U0 e ℓ L R O catalog j s)
  ⟨Function.update s.row j (TernaryOriginalRowMenu.row (A.J+2) ℓ seed),
    TernaryPhysicalDigitSpan.digitProjection A.J (TernaryOriginalRowMenu.seedRow (A.J+2) ℓ seed)::s.rows⟩
def run : ℕ→State (p := p) A
  | 0 => initial A
  | j+1 => step maps τ cap U V scoreBound Q I A b K n U0 e ℓ L R O catalog j
      (run j)
structure Budget (j : ℕ) (s : State (p := p) A) : Prop where
  paired : (p^(2*K))^j*current maps τ cap I A s.row L R O Q j K≤(9*pairFactor m F K)^j*U0
  left : p^j*collisions A s.row L j I.nB≤9^j*n^2
  right : p^j*collisions A s.row R j I.nC≤9^j*n^2
  length : s.rows.length=j
end ThreeSum.WeightedGlobalArenaSelectedBudgets
end
end WeightedCache3SUMRefinement_e1ae71d


