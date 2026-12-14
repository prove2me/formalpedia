-- Prove2me | Definitions.hex_49.hex_46.Def_DSubmissionAdaptiveNativeFreeRectangleBill2
-- name    : DSubmissionAdaptiveNativeFreeRectangleBill2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:20:34.43378+00:00
-- url     : https://prove2.me/theorems/49469b5f-ba9b-5b23-981c-00eb75b9ac13
-- title:
--   D module Submission.AdaptiveNative.FreeRectangleBill
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_48.hex_a4.Def_DSubmissionAdaptiveNativeFreeRectangleCacheRead2
import Definitions.hex_b7.hex_a6.Def_DSubmissionAdaptiveNativeWidthRectangleOrdinary2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The ordinary and recursive invoices for an emitted free fragment -/

namespace AdaptiveDFT.FreeRectangleBill
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveAxisPassRAM (ChildPort)
open MiddleGradeInjectionRAM (Data Rectangular)
open ChargedPreparedPlanRAM (Ranks)
open FreeRectangleCacheRAM (Result BundleShape fragment)
open FreeRectangleCacheRead (MapsOK routeBank)
open FreeQueryMixingRAM (Enough Valid)
open PreparedRectangleInvoice (price pieceWidths)
open RectangleCallbackLedgerRAM (AtWidth)
noncomputable section

def image (h : Handler ChildPort) (F : FreeRectangleBoundaryRAM.Plan.T) (U : Data) : Data :=
  FreeRectangleBoundaryRAM.image h F.1.1.1.1.1.1 F.1.1.1.1.1.2 F.1.1.1.1.2.1 F.2.2.1.1.1.2.1
    F.1.1.1.1.2.2 F.1.1.2 F.2.2.1.2 F.2.1.1.1.1 F.2.1.1.1.2 F.1.1.1.2 F.1.2 F.2.2.2
    F.2.1.2.1 F.2.1.2.2 U

/-- The runtime's array and rank contracts imply the itemized bill for
the exact emitted fragment, including the tag dispatch. -/
theorem cached (h : Handler ChildPort) (m aux f V n rin rout W cap : ℕ)
    (Y : Result.T) (R : Ranks.T) (U : Data) (p : ℕ → ℕ)
    (hShape : BundleShape m aux f V n Y) (hMaps : MapsOK m W V Y)
    (hV : V=2^(f*(2*(m+aux)))) (hU : Rectangular W rin V U)
    (hS : n+rin+V+2*(m+aux)+4≤cap) (hD : n+rout+V+2*(m+aux)+4≤cap)
    (hSpec : Y.2.2.2.1.len=n)
    (hMix : Enough Y.2.1.1.2.1.2 n V rout m rin cap)
    (hRank : ∀ j < m, ∀ r < rout, (R.look j (Tape.empty _)).look r 0≤rin)
    (hChild : ∀ u ∈ pieceWidths f (run fragment (Y,(rin,rout),R)).val.1, AtWidth h u (p u) cap) :
    let F := (run fragment (Y,(rin,rout),R)).val.1
    let b := PreparedGradeBoundaryRAM.rectangle.run h (F,U)
    b.OK (image h F.2.2 U) (WidthRectangleOrdinary.item F+price p (pieceWidths f F)) cap := by
  obtain ⟨labels,⟨⟨⟨⟨⟨H,m'⟩,hs,hd⟩,⟨f',ell⟩,V'⟩,scale⟩,⟨S,D⟩,spec,A,B⟩⟩ := Y
  change H=m+aux ∧ m'=m ∧ f'=f ∧ V'=V ∧
    0 < hs ∧ hs≤aux ∧ 0 < hd ∧ hd≤aux ∧ S.len=n ∧ D.len=n at hShape
  obtain ⟨hH,hm,hf,hv,hsp,hsa,hdp,hda,hSL,hDL⟩ := hShape
  subst H m' f' V'
  intro F b
  let C := FreePreparedPlanRAM.cache (m+aux) m hs hd f ell V scale S D spec A B
  let Q := FreePreparedPlanRAM.queries m R A B
  let P := FreeRectangleBoundaryRAM.plan (m+aux) m hs hd f rin rout ell V scale S D spec Q
  have hF := (FreeRectangleCacheRAM.fragment_ok (m+aux) m hs hd f ell V rin rout scale S D spec A B labels R).result
  change (run fragment ((labels,C),(rin,rout),R)).val = ((1,ChargedRectangleBoundaryRAM.Plan.blank,P),labels) at hF
  have hFr : F=(1,ChargedRectangleBoundaryRAM.Plan.blank,P) := congrArg Prod.fst hF
  have hIndex : Valid spec.len V rout rin Q := by
    intro j hj
    have hj' : j < m := hj
    have hRead : FreeQueryMixingRAM.queryAt Q j=(R.look j (Tape.empty _),A.look j (Tape.empty _),B.look j (Tape.empty _)) := by
      simp only [Q,FreePreparedPlanRAM.queries,FreeQueryMixingRAM.queryAt,Tape.look_tab,if_pos hj']
    rw [hRead]
    exact ⟨hMaps.alignment false j hj',hMaps.alignment true j hj',hRank j hj'⟩
  have hSource := hMaps.source
  have hTarget := hMaps.destination
  have hPos : 0 < m+aux := (hsp.trans_le hsa).trans_le (Nat.le_add_left _ _)
  have hUse : ∀ u ∈ PreparedRectangleInvoice.Free.widths P, AtWidth h u (p u) cap := by
    change ∀ u ∈ pieceWidths f F, _ at hChild
    rw [hFr] at hChild
    exact hChild
  have hCost := PreparedRectangleInvoice.Free.bill h (m+aux) m hs hd f rin rout ell V W cap
    scale S D spec Q U p hPos (Nat.add_le_add_left hsa m) (Nat.add_le_add_left hda m) hV hU
    hSource hTarget (hSL.symm ▸ hS) (hDL.symm ▸ hD) hIndex (hSpec.symm ▸ hMix) hUse
  have he := PreparedGradeBoundaryRAM.free_branch_ok h 1 (by decide) ChargedRectangleBoundaryRAM.Plan.blank P U _ _ cap hCost
  change (PreparedGradeBoundaryRAM.rectangle.run h (F,U)).OK (image h F.2.2 U) _ _
  rw [hFr]
  refine he.mono ?_ le_rfl
  unfold WidthRectangleOrdinary.item pieceWidths
  dsimp only [P,FreeRectangleBoundaryRAM.plan,FreeRectangleEndpointsRAM.config]
  rw [if_neg (by decide : (1:ℕ)≠0),if_neg (by decide : (1:ℕ)≠0)]
  omega

end
end AdaptiveDFT.FreeRectangleBill


