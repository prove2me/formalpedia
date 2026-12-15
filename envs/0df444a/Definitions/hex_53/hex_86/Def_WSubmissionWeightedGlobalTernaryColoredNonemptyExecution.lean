-- Prove2me | Definitions.hex_53.hex_86.Def_WSubmissionWeightedGlobalTernaryColoredNonemptyExecution
-- name    : WSubmissionWeightedGlobalTernaryColoredNonemptyExecution
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:40:31.249469+00:00
-- url     : https://prove2.me/theorems/5386973d-31cd-5f02-8bb6-b87ee6ad35a3
-- title:
--   W module Submission.Weighted.Global.TernaryColoredNonemptyExecution
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_7e.hex_ec.Def_WSubmissionWeightedGlobalTernaryColoredLoopCall
import Definitions.hex_31.hex_e7.Def_WSubmissionWeightedGlobalTernaryColoredFinishCall
import Definitions.hex_71.hex_2f.Def_WSubmissionWeightedGlobalTernaryColoredPreparationFields
import Definitions.hex_43.hex_3b.Def_WSubmissionWeightedGlobalTernaryColoredInitializationResources
import Definitions.hex_ea.hex_66.Def_WSubmissionWeightedGlobalTernaryColoredProgramIdentity
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_aa.hex_4a.Def_WSubmissionThreeSumApspLangLibLogs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredNonemptyExecution
open Light WeightedGlobalConcreteProfile WeightedGlobalColoredLoopSetup WeightedGlobalArenaLayout WeightedGlobalLocalParameters
open LightWeightedGlobalColoredSolver LightWeightedGlobalColoredInitializationProof
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
variable {κ : ℕ}

def tail (P : Profile κ) : Stmt :=
  .call 249 (loopArgs P.m P.F P.p (fixedAlpha P.m 2) (WeightedGlobalArenaSourceSetup.alphaRank P.m)
    (TernaryCodeSemantics.address P.output.val) (4^fixedLength P.m) (P.p^(2*P.K)) P.drift P.scale) 12 ;;
  .set 13 (k (fixedLength P.m) *' H 15) ;; .set 14 (k 2 *' v 13) ;;
  .call (252+WeightedGlobalExecutable.reportingMain (p:=P.p) P.K) postArgs 0

def postTime (P : Profile κ) (n free menu c : ℕ) (A B C : List ℤ) (initial : ℕ→ℤ)
    [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))] :=
  LightWeightedGlobalPreparedPostSelection.time
    (WeightedGlobalArenaSourceSetup.setup (r:=rounds P n) P.maps P.threshold P.cap P.output
      (WeightedGlobalColoredFinalReady.selected P n free menu c A B C initial)) P.H
    (WeightedGlobalColoredFinalReady.cleanup P n free A B C)
    (WeightedGlobalColoredTerminalReceipt.keysB P n free menu c A B C initial)
    (WeightedGlobalColoredTerminalReceipt.keysC P n free menu c A B C initial)

theorem ends {lim : Limits} {d : ℕ} (P : Profile κ) (n free menu c : ℕ)
    (A B C oldA oldB oldC : List ℤ) (initial : ℕ→ℤ) (locals : List ℤ)
    [Fact (Irreducible (WeightedGlobalComputedExtensionMenu.modulus P.p (dim P n) c))]
    (hcutoff : P.cutoff≤n) (hneed : (P.colorNeed n (n^κ)).Ok lim free d)
    (hmeta : WeightedGlobalPreparedOriginals.Metadata n (n^κ) A B C)
    (NA : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.av free n) n oldA A)
    (NB : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.bv free n) n oldB B)
    (NC : LightTernaryColorPrelude.Normalized initial (LightTernaryColorPrelude.cv free n) n oldC C)
    (hheader : Seg initial (LightWeightedGlobalColorPreparation.headerAt free n (LightColorParametersCosts.width n))
      (LightWeightedGlobalColorPreparationProof.header free n (n^κ) (rounds P n) (J P n) (q P n) menu A B C))
    (hOriginals : WeightedGlobalArenaPrefixInputs.Originals (input P n free A B C) (arrays P n free menu A B C)
      (q P n*q P n) P.radix P.radix n
      (WeightedGlobalComputedExtensionMenu.functional (p:=P.p) (c:=c) (dim_pos P n))
      (WeightedGlobalArenaFamilyBudget.seedAt (WeightedGlobalComputedExtensionMenu.seeds (p:=P.p) (d:=dim P n) (c:=c)))
      (WeightedGlobalArenaSelectedSigned.left (n^κ) P.radix (J P n) (fun i=>B.getD i 0))
      (WeightedGlobalArenaSelectedSigned.right (n^κ) P.radix (J P n) (fun i=>C.getD i 0))
      (WeightedGlobalArenaSelectedSigned.requester (n^κ) P.radix (J P n) (fun i=>A.getD i 0)) initial)
    (h1 : frame locals 1=(n:ℤ))
    (h5 : frame locals 5=(LightWeightedGlobalColorPreparation.headerAt free n (LightColorParametersCosts.width n):ℤ)) :
    let S:=setup P n free menu c A B C initial
    Ends lim P.color d (initChunk P.p (4^fixedLength P.m) P.F (tail P)) ⟨frame locals,initial⟩
      (LightWeightedGlobalArenaTemplate.time P.allocation.E+LightTernaryInitialBudgets.time P.K+
        S.initTime+postTime P n free menu c A B C initial+8000)
      (fun σ=>σ.loc 0=(if ∃i<A.length,∃j<B.length,∃k<C.length,
          C.getD k 0=A.getD i 0+B.getD j 0 then 1 else 0:ℤ) ∧
        Kept initial σ.mem (input P n free A B C).free) := by
  let S:=setup P n free menu c A B C initial
  let header:=LightWeightedGlobalColorPreparation.headerAt free n (LightColorParametersCosts.width n)
  let fn:=WeightedGlobalColoredPreparationFields.field P n free menu A B C
  let PT:=postTime P n free menu c A B C initial
  let Q:=fun σ : State=>σ.loc 0=(if ∃i<A.length,∃j<B.length,∃k<C.length,
      C.getD k 0=A.getD i 0+B.getD j 0 then 1 else 0:ℤ) ∧ Kept initial σ.mem S.input.free
  have Bnd:=WeightedGlobalColoredInitializationResources.bounds P n free A B C hneed hmeta
  have hinputs:=P.inputGuards n hcutoff
  have HR:=ready (depth:=d+2) P n free menu c A B C initial Bnd.hardware hmeta hinputs hOriginals
  have hEnd:=WeightedGlobalColoredPreparationFields.header_before P n free A B C
  change header+19≤(input P n free A B C).free at hEnd
  have hspace : (input P n free A B C).free≤lim.space := by have:=Bnd.hardware.cells;omega
  have hread:=WeightedGlobalColoredPreparationFields.reads hheader
  have next : ∀σ, Initialized P.allocation.D P.allocation.E P.K P.radix (P.p^(2*P.K)) P.drift P.scale
      n (n^κ) S.input.free (q P n) (J P n) (A.length*2^(J P n))
      (WeightedGlobalColoredLoopCall.initValues P n free menu A B C) (frame locals) σ.loc initial σ.mem →
      Ends lim P.color d (tail P) σ (S.initTime+PT+2000) Q := by
    intro σ HI
    have hloc5 : σ.loc 5=(header:ℤ) := HI.header.trans h5
    have hR : σ.mem (header+15)=(rounds P n:ℤ) :=
      (HI.kept _ (by change header+15<(input P n free A B C).free;omega)).trans (hread 15 (by decide))
    have hJ : σ.mem (header+16)=(J P n:ℤ) :=
      (HI.kept _ (by change header+16<(input P n free A B C).free;omega)).trans (hread 16 (by decide))
    have hc:=WeightedGlobalColoredLoopCall.call (d:=d) P n free menu c A B C initial (frame locals) σ.loc σ.mem
      HI HR hloc5 hR hJ (by omega)
    unfold tail
    apply Ends.pieceThen hc (hT:=by change 25+S.initTime≤S.initTime+PT+2000;omega)
    intro ω hw
    rcases hw with ⟨h12,hInv,hkeep⟩
    have hf:=WeightedGlobalColoredFinishCall.finish (d:=d) P n free menu c A B C oldA oldB oldC initial ω.mem ω.loc
      NA NB NC hmeta hcutoff (Bnd.hardware.mono le_rfl le_rfl (by omega)) hInv hheader hEnd
      ((hkeep 5 (by decide)).trans hloc5) ((hkeep 6 (by decide)).trans HI.arena)
      ((hkeep 7 (by decide)).trans HI.capacity) ((hkeep 10 (by decide)).trans HI.liveHost) h12
    exact hf.mono (by change 1000+PT≤S.initTime+PT+2000-(25+S.initTime);omega) (fun _ h=>h)
  have hi:=LightWeightedGlobalColoredInitializationProof.ends_then
    (radix:=P.radix) (D:=P.allocation.D) (E:=P.allocation.E) (K:=P.K) (bDigit:=P.radix)
    (a:=P.p^(2*P.K)) (b:=P.drift) (scaleBase:=P.scale) (p:=P.p) (R:=4^fixedLength P.m) (F:=P.F)
    S.raws S.words S.mapCodes
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map (TernaryCanonicalDictionaries.native false P.maps))
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map TernaryCanonicalDictionaries.wordCode)
    ((WeightedGlobalExecutable.leftRecords P.maps P.cap).map TernaryCanonicalDictionaries.mapCode)
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map (TernaryCanonicalDictionaries.native true P.maps))
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map TernaryCanonicalDictionaries.wordCode)
    ((WeightedGlobalExecutable.rightRecords P.maps P.cap).map TernaryCanonicalDictionaries.mapCode)
    (WeightedGlobalColoredProgramIdentity.suffix P) locals initial fn h1 h5 hread hEnd
    (by have:=hinputs.1;omega) P.radix_gt_one.le hneed.space Bnd.finish Bnd.inputWord Bnd.exponentWord
    Bnd.menu Bnd.constants Bnd.budgetWord Bnd.depthBound (tail P) Q
    (fun σ h=>by
      change Ends lim (WeightedGlobalColoredProgramIdentity.libraries P++WeightedGlobalColoredProgramIdentity.suffix P)
        d (tail P) σ (S.initTime+PT+2000) Q
      rw [←WeightedGlobalColoredProgramIdentity.color_eq]
      exact next σ h)
  change Ends lim (WeightedGlobalColoredProgramIdentity.libraries P++WeightedGlobalColoredProgramIdentity.suffix P) _ _ _ _ _ at hi
  rw [←WeightedGlobalColoredProgramIdentity.color_eq] at hi
  exact hi.mono (by
    change LightWeightedGlobalColoredInitializationProof.time P.allocation.E P.K+(S.initTime+PT+2000)≤
      LightWeightedGlobalArenaTemplate.time P.allocation.E+LightTernaryInitialBudgets.time P.K+S.initTime+PT+8000
    unfold LightWeightedGlobalColoredInitializationProof.time
    omega) (fun _ h=>h)

end ThreeSum.WeightedGlobalColoredNonemptyExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


