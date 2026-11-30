-- Prove2me | Definitions.hex_82.hex_d3.Def_Submission_ThreeSum_LightTernaryWantedCanonical
-- name    : Submission_ThreeSum_LightTernaryWantedCanonical
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T10:00:22.72602+00:00
-- url     : https://prove2.me/theorems/82d3789d-e93f-499d-85de-5ba154775145
-- title:
--   Light Ternary Wanted Canonical
-- statement:
--   Definitions and structural lemmas for Light Ternary Wanted Canonical, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryWantedCanonical.lean

import Definitions.hex_12.hex_2a.Def_Submission_ThreeSum_TernaryWantedLittleEndian
import Definitions.hex_8d.hex_5a.Def_Submission_ThreeSum_LightSignedFiniteTable
import Definitions.hex_91.hex_ef.Def_Submission_ThreeSum_LightTernaryDivide
import Definitions.hex_69.hex_a7.Def_Submission_ThreeSum_LightResidues
import Definitions.hex_37.hex_9d.Def_Submission_ThreeSum_WantedPairs
import Theorems.hex_f2.hex_2e.Thm_Light_Ends_call
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_4f.hex_fd.Thm_Light_Ends_skip
import Theorems.hex_48.hex_55.Thm_Light_Ends_store
import Theorems.hex_df.hex_35.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_append
import Theorems.hex_0b.hex_d3.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_length
import Theorems.hex_33.hex_5b.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_length
import Theorems.hex_b1.hex_ec.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_succ
import Theorems.hex_41.hex_1c.Thm_ThreeSum_TernaryWantedCanonical_codeLimit_base
import Theorems.hex_df.hex_74.Thm_ThreeSum_TernaryWantedCanonical_codeLimit_child
import Theorems.hex_13.hex_01.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_length
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_succ
import Theorems.hex_1b.hex_ee.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_length
import Theorems.hex_fa.hex_cc.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_succ
import Theorems.hex_02.hex_eb.Thm_ThreeSum_TernaryWantedRadix_child_target_bound
import Theorems.hex_20.hex_34.Thm_ThreeSum_TernaryWantedRadix_codeLimit_base
import Theorems.hex_fd.hex_d3.Thm_ThreeSum_TernaryWantedRadix_codeLimit_child
import Theorems.hex_76.hex_69.Thm_ThreeSum_TernaryWantedRadix_localBucket_eq_of_emod
import Theorems.hex_d7.hex_36.Thm_ThreeSum_TernaryWantedRadix_mem_localBucket
import Theorems.hex_01.hex_4f.Thm_ThreeSum_TernaryWantedRadix_wantedCodes_length
import Theorems.hex_6e.hex_d7.Thm_ThreeSum_TernaryWantedRadix_wantedCodes_succ
import Theorems.hex_de.hex_be.Thm_ThreeSum_TernaryWantedRadix_wantedOutputs_length_le
attribute [local simp] ThreeSum.TernaryWantedCanonical.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_append
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedLittleEndian.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedRadix.mem_localBucket


set_option autoImplicit false
namespace ThreeSum.LightTernaryWantedCanonical
open Light
open TernaryWantedRadix (localBucket mem_localBucket localBucket_eq_of_emod wantedOutputs wantedOutputs_length_le child_target_bound codeLimit codeLimit_base codeLimit_child)
open TernaryWantedLittleEndian (wantedCodes wantedCodes_length wantedCodes_succ encode)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
def recordSteps (pSelf pDivide P R S : ℕ) (raws : List ℤ) (words maps : List ℕ) : List ℕ → Stmt
  | [] => .skip
  | i::is =>
      .call pDivide [v 1 -' LightSignedFiniteTable.literal (raws.getD i 0),k P,v 8] 9 ;;
      .call pSelf [v 0 -' k 1,v 9,v 2 +' v 3 *' k (words.getD i 0),v 3 *' k R,
        v 4 +' v 5 *' k (maps.getD i 0),v 5 *' k S,v 6,v 10,v 8] 10 ;;
      recordSteps pSelf pDivide P R S raws words maps is
def selector (pSelf pDivide P R S : ℕ) (raws : List ℤ) (words maps : List ℕ) : List ℕ → Stmt
  | [] => .skip
  | r::rs => .ite (v 11 =' k r)
      (recordSteps pSelf pDivide P R S raws words maps (localBucket (P : ℤ) raws (r : ℤ)))
      (selector pSelf pDivide P R S raws words maps rs)
def body (pSelf pDivide pEmod P R S : ℕ) (raws : List ℤ) (words maps : List ℕ) : Stmt :=
  .ite (k 0 <' v 0)
    (.call pEmod [v 1,k P,v 8] 11 ;;
      .set 10 (v 7) ;;
      selector pSelf pDivide P R S raws words maps (List.range P) ;;
      .set 0 (v 10))
    (.store (v 7) (v 6) ;;
      .store (v 7 +' k 1) (v 2) ;;
      .store (v 7 +' k 2) (v 4) ;;
      .set 0 (v 7 +' k 3))
def program (P R S : ℕ) (raws : List ℤ) (words maps : List ℕ) : Program :=
  [body 0 1 3 P R S raws words maps,LightTernaryDivide.body 2,LightOutputDecodeDivide.body,emodBody]
def overhead (P V : ℕ) : ℕ := LightResidues.residueBudget (2*V)+10*P+40
def stepCost (V : ℕ) : ℕ := LightTernaryDivide.time (2*V)+100
def time (P C V : ℕ) : ℕ → ℕ
  | 0 => 40
  | j+1 => overhead P V+C*(stepCost V+time P C V j)
variable {lim : Limits} {Prog : Program} {d : ℕ}
abbrev rowCells := TernaryWantedCanonicalPairs.rowCells
abbrev rowCells_length := TernaryWantedCanonicalPairs.rowCells_length
abbrev rowCells_append := TernaryWantedCanonicalPairs.rowCells_append
def branchCodes (P R S : ℕ) (raws : List ℤ) (words maps : List ℕ) (j : ℕ) (x : ℤ) (code scale mapCode mapScale : ℕ)
    (is : List ℕ) : List (ℕ × ℕ) := is.flatMap fun i =>
      wantedCodes (P : ℤ) raws words maps j ((x-raws.getD i 0)/(P : ℤ))
        R S (code+scale*words.getD i 0) (scale*R) (mapCode+mapScale*maps.getD i 0) (mapScale*S)
end ThreeSum.LightTernaryWantedCanonical


