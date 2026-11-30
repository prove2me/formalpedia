-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaGuardTransport.span_guard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T22:11:44.673662+00:00
-- url     : https://prove2.me/submissions/5bbe5807-a85d-48b5-9037-04ef557a8183

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_2a.hex_22.Def_Submission_Weighted_Global_TernaryArenaCandidateGuard
import Definitions.hex_a4.hex_2b.Def_Submission_Weighted_Global_TernaryArenaScoreScan
import Definitions.hex_11.hex_c4.Def_Submission_Weighted_Global_LightTernaryControllerFull
import Definitions.hex_b7.hex_09.Def_Submission_Weighted_Global_TernaryArenaGuardTransport
import Theorems.hex_e1.hex_9d.Thm_ThreeSum_WeightedGlobalArenaGuardTransport_guard
import Theorems.hex_c0.hex_4b.Thm_Light_Ends_append
import Theorems.hex_84.hex_c5.Thm_Light_Exec_append
import Theorems.hex_12.hex_bc.Thm_Light_Meets_append
import Theorems.hex_df.hex_ff.Thm_Light_SegN_read
import Theorems.hex_c6.hex_75.Thm_Light_SolvesN_append
import Theorems.hex_43.hex_18.Thm_Light_Solves_append
import Theorems.hex_db.hex_36.Thm_ThreeSumApsp_AbsLe_append
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_1f.hex_0d.Thm_ThreeSum_SourceBucketView_read
import Theorems.hex_4e.hex_7d.Thm_ThreeSum_WeightedFrontendResources_controls
import Theorems.hex_d5.hex_39.Thm_ThreeSum_WeightedGlobalArenaCandidateGuard_guard
import Theorems.hex_45.hex_83.Thm_ThreeSum_WeightedGlobalArenaLayout_before
import Theorems.hex_8f.hex_ea.Thm_ThreeSum_WeightedGlobalArenaLayout_region_space
import Theorems.hex_0c.hex_10.Thm_ThreeSum_WeightedGlobalArenaScoreScan_KeepInputs_trans
import Theorems.hex_7e.hex_d5.Thm_ThreeSum_WeightedGlobalArenaSourceControls_controls
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed
import Theorems.hex_29.hex_f6.Thm_ThreeSum_WeightedGlobalFrontendResources_controls
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row


noncomputable section
namespace ThreeSum.WeightedGlobalArenaGuardTransport
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open LightWeightedGlobalSeedScoreFactory WeightedGlobalArenaSeedCandidate WeightedGlobalArenaScoreScan
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
private theorem coefficient_word_le (J p b power : ℕ) :
    LightPrimeCoefficient.word p≤LightTernaryAppendKeys.word (J+2) p b power := by
  have hm : (p+1)*(p+1)≤(p+1)*(p+b+1) := Nat.mul_le_mul_left _ (by omega)
  have hn : (p+1)*(p+b+1)≤(J+3)*((p+1)*(p+b+1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hp := hm.trans hn
  unfold LightPrimeCoefficient.word LightTernaryAppendKeys.word LightSignedRowHash.word
  nlinarith
end ThreeSum.WeightedGlobalArenaGuardTransport
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaGuardTransport
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open LightWeightedGlobalSeedScoreFactory WeightedGlobalArenaSeedCandidate WeightedGlobalArenaScoreScan
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace ThreeSum.WeightedGlobalArenaGuardTransport
theorem _root_.solution {lim : Limits} {depth K U seed positionCap : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (A : Inputs) (D : Data (config p r I A seed))
    (μ ν : ℕ→ℤ) (L R : ℕ→ℕ→ℤ)
    (M : WeightedGlobalArenaSeedPrimitiveGuards.Reads I A seed D μ positionCap)
    (G : WeightedGlobalArenaSeedScoreReady.TensorGuard (lim := lim) (depth := depth) (K := K) (U := U)
      maps τ cap Q I A D μ L R)
    (B : WeightedGlobalArenaCandidateGuard.Resources (lim := lim) (depth := depth) (positionCap := positionCap) maps τ I A D)
    (h : KeepInputs I μ ν) (hprefix : I.prefixFree=addr I.free I.capacity 13)
    (hτ : 0<τ) (hraw : 1≤(WeightedGlobalGoodOutputCatalog.raws maps τ).length)
    (hpaired : |(WeightedGlobalArenaCandidateGuard.actual maps τ cap U Q I A seed D L R).score K|≤lim.word)
    (hnewSpan : A.J*p^(r-1)*p≤I.capacity) :
    LightWeightedGlobalControllerFactory.SpanGuard (config p r I A seed) D lim depth
      (addr I.free I.capacity 8) ν := by
  have H := guard maps τ cap Q I A D μ ν L R M G B h hprefix hτ hraw hpaired
  have ha := H.1.append
  have hs := H.1.span
  have hp : 0<p := (Fact.out : p.Prime).pos
  have hsource : A.J*p^(r-1)≤I.capacity :=
    (Nat.le_mul_of_pos_right _ hp).trans hnewSpan
  have rowBefore : (config p r I A seed).row+A.J≤addr I.free I.capacity 8 := by
    have hm := M.menu
    have hfree : I.free≤addr I.free I.capacity 8 := by unfold addr; omega
    omega
  refine {
    represents:=hs.represents
    rowsPos:=by change 0<p^(r-1); positivity
    spaceWord:=G.wordSpace
    source:=before (by decide) hsource
    row:=rowBefore
    output:=region_space (by decide) hnewSpan G.capacity.endSpace
    word:=(Int.ofNat_le.mpr (coefficient_word_le A.J p D.bB (p^(r-1)))).trans ha.Bword
    controls:=hs.controls
    bounded:=hs.bounded
    read:=hs.read
    rowRead:=?_
    depth:=by have := ha.depth; omega }
  intro i hi
  have hd : D.coeff i=LightStoredSpan.rowValues (TernaryPhysicalDigitSpan.physicalDigits D.logicalRow) i := hs.digits i hi
  rw [←hd]
  exact ha.coeffRead i (by change i<A.J+2; change i<A.J at hi; omega)
end ThreeSum.WeightedGlobalArenaGuardTransport
