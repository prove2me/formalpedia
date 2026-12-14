-- Prove2me | Definitions.hex_17.hex_ce.Def_DSubmissionAdaptiveNativeWidthFreeCallbacks2
-- name    : DSubmissionAdaptiveNativeWidthFreeCallbacks2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:27:40.409545+00:00
-- url     : https://prove2.me/theorems/17ceb08e-f001-55cf-b6fe-3f67e75ee7b6
-- title:
--   D module Submission.AdaptiveNative.WidthFreeCallbacks
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_19.hex_89.Def_DSubmissionAdaptiveNativeWidthRectangleLedger2
import Definitions.hex_8b.hex_9a.Def_DSubmissionAdaptiveNativeCompiledBoundaryKernelRAM2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Callback membership for a free fragment in the emitted grade traversal -/
namespace AdaptiveDFT.WidthFreeCallbacks
open OAI.PowerSaving OAI.PowerSaving.RAM
open LinearMiddleWidthPlanRAM (L m f t volume W B slots groups)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectanglePlansRAM (plans size adjacent)
open LinearMiddleTraversalSetupRAM (rankTable bits)
open PreparedBoundaryAssemblyRAM (Fragment Fragments pieces)
open PreparedRectangleInvoice (pieceWidths boundaryWidths traversalWidths)
open EmittedGradeBankRAM (freeFragment)
noncomputable section

/-- Signed pieces read from an assembled fragment tape contribute their
individual child widths to the corresponding boundary. -/
theorem piece {f W B V i w : ℕ} (id : Tape ℕ) (P : Fragments.T) (hi : i<P.len)
    (hw : w∈pieceWidths f (P.look i Fragment.blank).1) :
    w∈boundaryWidths f (PreparedBoundaryAssemblyRAM.output W B V id P) := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  change w∈pieceWidths f ((pieces P).look i _)
  simpa only [pieces,Tape.look_tab,if_pos hi] using hw

/-- Every visited boundary in either adjacent orientation appears in the
width's repeated traversal, as soon as its two grade indices are in range. -/
theorem boundary (k src dst w : ℕ) (hs : src≤t k) (hd : dst≤t k) (he : adjacent src dst)
    (hw : w∈boundaryWidths (f k) (GradeBoundaryLinkRAM.planAt (plans k) src dst)) :
    w∈WidthRectangleLedger.callbacks k := by
  have ht : w∈traversalWidths (f k) (t k) (plans k) := by
    rcases he with hup|hdown
    · subst dst
      exact PreparedRectangleInvoice.up_mem _ _ _ _ (by omega) hw
    · let r := t k-src
      have hsrc : t k-r=src := by dsimp [r]; omega
      have hdst : t k-r-1=dst := by omega
      apply PreparedRectangleInvoice.down_mem (f k) (t k) (plans k) r (by dsimp [r]; omega)
      simpa only [hsrc,show src-1=dst by omega] using hw
  apply List.mem_flatten.mpr
  refine ⟨traversalWidths (f k) (t k) (plans k),List.mem_replicate.mpr ⟨?_,rfl⟩,ht⟩
  exact (Nat.mul_pos (Nat.two_pow_pos _) (Nat.zero_lt_succ _)).ne'

/-- Locate the exact compiled free fragment in the concatenated tape, first
using its prefix length within the free bank and then the charged prefix. -/
theorem free_piece (L a m f rin rout V W : ℕ) (ha : Even a) (R : ChargedPreparedPlanRAM.Ranks.T)
    (F : FreePlanBankRAM.Layers.T) (u i w : ℕ) (hu : u<F.len) (hi : i<(FreePlanFragmentsRAM.atLayer F u).len)
    (hw : w∈pieceWidths f (freeFragment F rin rout R u i).1) :
    w∈boundaryWidths f (GradeBoundaryPlanRAM.output L a m f rin rout V W ha R F) := by
  let C := ChargedPlanFragmentsRAM.output L a m f rout V ha R
  let Q := FreePlanFragmentsRAM.emitted F rin rout R
  let rows := FreePlanFragmentsRAM.output F rin rout R
  let all := GradeBoundaryPlanRAM.fragments L a m f rin rout V ha R F
  let n := (TapeConcatRAM.prefixTape Fragment.blank Q u).len+i
  have hr : Q.look u (Tape.empty _)=Tape.tab (FreePlanFragmentsRAM.atLayer F u).len (freeFragment F rin rout R u) := by
    change (Tape.tab F.len _).look u _=_
    rw [Tape.look_tab,if_pos hu]
    rfl
  have hi' : i<(Q.look u (Tape.empty _)).len := hr ▸ hi
  have hn : n<rows.len := by
    have hb := TapeConcatRAM.prefix_mono Fragment.blank Q (Nat.succ_le_of_lt hu)
    change (TapeConcatRAM.prefixTape Fragment.blank Q u).len+(Q.look u (Tape.empty _)).len≤rows.len at hb
    dsimp only [n]; omega
  have hQ : rows.look n Fragment.blank=freeFragment F rin rout R u i :=
    (TapeConcatRAM.prefix_read Fragment.blank Q hu hi').trans (by rw [hr,Tape.look_tab,if_pos hi])
  have hx : all.look (C.len+n) Fragment.blank=freeFragment F rin rout R u i :=
    (TapeConcatRAM.appended_right Fragment.blank C rows n hn).trans hQ
  have hiAll : C.len+n<all.len := Nat.add_lt_add_left hn C.len
  exact piece _ all hiAll (hx.symm ▸ hw)

/-- At an occupied cache position, each width invoiced by its free
fragment occurs in the actual width-only planner's callback list. -/
theorem mem (k src dst u i w : ℕ) (hs : src≤t k) (hd : dst≤t k) (he : adjacent src dst)
    (hu : u<(WidthRectangleCacheRAM.free k).len) (hi : i<(FreePlanFragmentsRAM.atLayer (WidthRectangleCacheRAM.free k) u).len)
    (hw : w∈pieceWidths (f k) (freeFragment (WidthRectangleCacheRAM.free k) (size k src) (size k dst)
      (rankTable (bits k) src dst) u i).1) : w∈WidthRectangleLedger.callbacks k := by
  apply boundary k src dst w hs hd he
  rw [GradeBoundaryLinkRAM.planAt,WidthRectanglePlansRAM.plan_read k src dst (by omega) (by omega),
    WidthRectanglePlansRAM.planAt,if_pos he]
  exact free_piece _ _ _ _ _ _ _ _ _ _ _ u i w hu hi hw

/-- The same membership in the bank's typed occupied-layer/row indexing. -/
theorem numbered (k src dst : ℕ) (hs : src≤t k) (hd : dst≤t k) (he : adjacent src dst)
    (u : Fin (LinearFreeDescriptorsRAM.oddCount (L k))) (i : Fin (FreePlanBankRAM.rowCount (L k) (colorBits k) (2*u.val+1))) (w : ℕ)
    (hw : w∈pieceWidths (f k) (freeFragment (CompiledBoundaryKernelRAM.freeBank (L k) (alpha k) (colorBits k) (m k) (f k))
      (size k src) (size k dst) (rankTable (bits k) src dst) u.val i.val).1) : w∈WidthRectangleLedger.callbacks k := by
  have hdim := WidthRectangleCacheRAM.dim k
  have hvol := WidthRectangleLedger.physical_volume k
  have heq : CompiledBoundaryKernelRAM.freeBank (L k) (alpha k) (colorBits k) (m k) (f k)=WidthRectangleCacheRAM.free k := by
    unfold CompiledBoundaryKernelRAM.freeBank WidthRectangleCacheRAM.free
    congr 1
    · change 2^(2*(m k+(L k*alpha k+1))*f k)=volume k
      change 2^(f k*(2*(m k+L k*alpha k+1)))=volume k at hvol
      rw [←hvol]; congr 1; ring
    · unfold LinearFreeCoverPencil.normalization WidthRectangleCacheRAM.norm
      rw [hdim]
  rw [heq] at hw
  have hi : i.val < (FreePlanFragmentsRAM.atLayer (WidthRectangleCacheRAM.free k) u.val).len := by
    simp only [FreePlanFragmentsRAM.atLayer,WidthRectangleCacheRAM.free,FreePlanBankRAM.bank,Tape.look_tab,
      if_pos u.isLt,Tape.len_tab]
    exact i.isLt
  exact mem k src dst u.val i.val w hs hd he u.isLt hi hw

end
end AdaptiveDFT.WidthFreeCallbacks


