-- Prove2me | Definitions.hex_6d.hex_81.Def_DSubmissionAdaptiveNativeWidthRectangleOrdinaryShape2
-- name    : DSubmissionAdaptiveNativeWidthRectangleOrdinaryShape2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:15:22.794663+00:00
-- url     : https://prove2.me/theorems/6d8175f9-7cd8-5c06-9b0e-a141530ea1c6
-- title:
--   D module Submission.AdaptiveNative.WidthRectangleOrdinaryShape
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_25.hex_48.Def_DSubmissionAdaptiveNativeWidthRectangleCacheRAM2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Shape of the live spectrum and global output-label tape in each emitted free rectangle -/
namespace AdaptiveDFT.WidthRectangleOrdinaryShape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearMiddleWidthPlanRAM (m L d volume f)
open WidthRectangleCacheRAM (alpha colorBits)
noncomputable section
set_option maxHeartbeats 1200000
theorem row_extra (L a k m f V u i : ℕ) (norm : ℂ) (P : Tape ℂ)
    (ha : Even a) (hq : a+2=2^(k+1))
    (hu : u < LinearFreeDescriptorsRAM.oddCount L) (hi : i < FreePlanBankRAM.rowCount L k (2*u+1)) :
    let s := 2*u+1
    let Y := FreePlanBankRAM.row L k m (L*a+1) f V s norm P i
    Y.1.len=2^(s*k) ∧ Y.2.1.1.2.1.2=s*k ∧ Y.2.2.2.1.len=2^(s*k) := by
  intro s Y
  open LinearFreeDescriptorsRAM in
    obtain ⟨g,hg,j,hj,b,hb,c,hc,he⟩ := bank_complete (SparseMiddleGradesRAM.grade L s)
      (live s k) (outside L k s) (2^s) i hi
  have hg' : g < L.choose s := by simpa only [SparseMiddleGradesRAM.grade_len] using hg
  let A := LinearFreeDescriptorsRAM.output L k s
  let I : LinearFreeMembersRAM.Input.T := ((L,k),A.1,A.2.look i LinearFreeDescriptorsRAM.Descriptor.blank)
  let layer := (run LinearFreeDescriptorsRAM.compile (L,k)).val.look u LinearFreeDescriptorsRAM.Output.blank
  have hA : layer=A := by
    dsimp only [layer]; rw [(LinearFreeDescriptorsRAM.compile_ok L k).result,
      LinearFreeDescriptorsRAM.family,Tape.look_tab,if_pos hu]
  have hx := FreeRectangleCacheRAM.charts_at L k u g j b c hu hg' hj hb hc
  change (run LinearFreeChartSetupRAM.prepare ((L,k),layer.1,layer.2.look _ _)).OK _ _ _ at hx
  rw [hA,←he] at hx
  have hdesc := LinearFreeDescriptorsRAM.compile_read L k u g j b c hu hg' hj hb hc
  change layer.2.look _ _ = _ at hdesc
  rw [hA,←he] at hdesc
  let J : Fin (AdaptiveLinearCondition.roundBudget (k+1) s) := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
  have hJ := (LinearFreeDescriptorsRAM.lt_live_iff J).mp hj
  let n := 2^(s*k)
  let mask := (SparseMiddleGradesRAM.grade L s).look g 0
  let E := fun dst => LinearFreeMembersRAM.endpoint dst (2^(k+1)) L mask b c (LinearFreeMembersRAM.Z J hJ)
  let id := fun dst (r : Fin n) => ((E dst).look r.val (0,Tape.empty _)).1
  let v := fun dst (r : Fin n) => ChargedFrameWordsRAM.anchors a L (id dst r)
  obtain ⟨he',hp,h₁,h₂⟩ := LinearFreePrefixGeometry.occupied (L:=L) ha (show Odd s from ⟨u,rfl⟩) hq g j b c hg' hj hc
  change (run LinearFreeChartSetupRAM.prepare I).OK (LinearFreeChartSetupRAM.banks L (2^(k+1)) (E false) (E true)) _ _ at hx
  have hl : E false=ChargedFrameBanksRAM.words (v false) (id false) := he' false
  have hr : E true=ChargedFrameBanksRAM.words (v true) (id true) := he' true
  rw [←hq,hl,hr] at hx
  obtain ⟨maps,hMaps,_,_⟩ := FreeRectangleCacheRAM.compile_numbered ha m f V s norm P I (v false) (v true)
    (id false) (id true) hp h₁ h₂ _ _ hx
  change (run FreeRectangleCacheRAM.compile (FreeRectangleCacheRAM.packet m (L*a+1) f V s norm P I)).val.1.len=_ ∧
    (run FreeRectangleCacheRAM.compile (FreeRectangleCacheRAM.packet m (L*a+1) f V s norm P I)).val.2.1.1.2.1.2=_ ∧
    (run FreeRectangleCacheRAM.compile (FreeRectangleCacheRAM.packet m (L*a+1) f V s norm P I)).val.2.2.2.1.len=_
  rw [hMaps.result]
  refine ⟨rfl,rfl,?_⟩
  change (A.1.2.look (A.2.look i _).1.2 _).len=_
  rw [hdesc]
  change ((LinearCoverLiveSpectrumRAM.spectra s k).look J.val (Tape.empty _)).len=_
  rw [Tape.look_of_lt _ _ (show J.val < (LinearCoverLiveSpectrumRAM.spectra s k).len from J.isLt)]
  simp only [LinearCoverLiveSpectrumRAM.spectra,dif_pos hJ]
  rfl

theorem cache_extra (k : ℕ) {u i : ℕ} (hu : u < (WidthRectangleCacheRAM.free k).len)
    (hi : i < (FreePlanFragmentsRAM.atLayer (WidthRectangleCacheRAM.free k) u).len) :
    let ell := (2*u+1)*colorBits k
    let X := FreePlanFragmentsRAM.atRow (WidthRectangleCacheRAM.free k) u i
    X.1.len=2^ell ∧ X.2.1.1.2.1.2=ell ∧ X.2.2.2.1.len=2^ell := by
  intro ell X
  let F := WidthRectangleCacheRAM.free k
  let N := FreePlanBankRAM.rowCount (L k) (colorBits k) (2*u+1)
  have hu' : u < LinearFreeDescriptorsRAM.oddCount (L k) := hu
  have hr : FreePlanFragmentsRAM.atLayer F u =
      Tape.tab N (FreePlanBankRAM.row (L k) (colorBits k) (m k) (L k*alpha k+1)
        (f k) (volume k) (2*u+1) (WidthRectangleCacheRAM.norm k) (LinearChargedCoefficientsRAM.products (L k))) := by
    simp only [F,FreePlanFragmentsRAM.atLayer,WidthRectangleCacheRAM.free,FreePlanBankRAM.bank,Tape.look_tab,if_pos hu',N]
  have hiF : i < (FreePlanFragmentsRAM.atLayer F u).len := hi
  have hi' : i < N := by simpa only [hr,Tape.len_tab] using hiF
  change let Y := (FreePlanFragmentsRAM.atLayer F u).look i FreeRectangleCacheRAM.Result.blank;
           Y.1.len=2^ell ∧ Y.2.1.1.2.1.2=ell ∧ Y.2.2.2.1.len=2^ell
  rw [hr,Tape.look_tab,if_pos hi']
  exact row_extra _ _ _ _ _ _ _ _ _ _ (WidthRectangleCacheRAM.alpha_even k)
      (WidthRectangleCacheRAM.alphabet k) hu' hi'

end
end AdaptiveDFT.WidthRectangleOrdinaryShape


