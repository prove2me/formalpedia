-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_ledger_query_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:51:18.883255+00:00
-- url     : https://prove2.me/submissions/66259bc5-04b8-421e-8328-ef0a8ddcaef5

import Definitions.hex_7f.hex_7c.Def_DynApproxIdx_Main_NativeFallbackLedgerQueryFloor
import Theorems.hex_79.hex_fc.Thm_DynApproxIdx_Main_native_rejected_live_query_ready
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
import Theorems.hex_cf.hex_c0.Thm_DynApproxIdx_Main_native_run_rejected_hard_query
import Theorems.hex_37.hex_c8.Thm_DynApproxIdx_Main_native_install_fixed_scale_residual_handlers
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame
import Theorems.hex_f0.hex_ba.Thm_DynApproxIdx_Main_native_raw_tree_depth_bound
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeFallbackLedgerQueryFloor
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeFallbackLedgerEditFloor (FallbackAtFloor)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory isEdit)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc commitPc Result)
open DynApproxIdx.Main.FixedScaleController (header observe)
open DynApproxIdx.Main.NativeFallbackImage (Fallback Fits windows outside)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch width descriptor)
set_option maxHeartbeats 3000000

theorem textAtSucc (σ : List DynApproxIdx.Main.Op) (i : ℕ) (o : DynApproxIdx.Main.Op) (h : σ[i]?=some o) :
    textAt σ (i+1)=o.apply (textAt σ i) := by
  have hi : i < σ.length := (List.getElem?_eq_some_iff.mp h).1
  have ho : σ[i]=o := (List.getElem?_eq_some_iff.mp h).2
  simp only [textAt,List.take_add_one,List.getElem?_eq_getElem hi,List.foldl_append]
  simp [ho]

theorem completeFacts {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c d : Config w) (t : ℕ)
    (hc : complete P η c=some d) (ht : time P η c=(t : ℕ∞)) :
    IsCompleted P (run P η c t) ∧ ∀j<t,¬IsCompleted P (run P η c j) := by
  classical
  unfold complete at hc
  split at hc
  · rename_i h
    have tf : time P η c=((Nat.find h : ℕ) : ℕ∞) := by
      unfold time
      exact le_antisymm (iInf_le_of_le _ (iInf_le_of_le (Nat.find_spec h) le_rfl))
        (le_iInf fun j=>le_iInf fun hj=>ENat.natCast_le_natCast.mpr (Nat.find_min' h hj))
    rw [ht] at tf
    have eq : t=Nat.find h := by exact_mod_cast tf
    subst eq
    exact ⟨Nat.find_spec h,fun j hj=>Nat.find_min h hj⟩
  · simp at hc

theorem leRealOf {x : ℕ∞} {n : ℕ} {b : ℝ} (h : x ≤ (n : ℕ∞)) (hb : (n : ℝ) ≤ b) : LeReal x b := by
  have fin : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) h
  obtain ⟨m,rfl⟩:=ENat.ne_top_iff_exists.mp fin
  exact ⟨m,rfl,le_trans (by exact_mod_cast (ENat.coe_le_coe.mp h)) hb⟩

theorem windowCard (U inv M : ℕ) : (windows U inv M).card ≤ 2*M+8 := by
  unfold windows
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (Finset.Ico (pattern U inv) (pattern U inv+M)) (Finset.Ico (snapshot U inv) (snapshot U inv+M))
  simp [NativeRawSearchSpace.workspace] at this ⊢
  omega

theorem histLen (σ : List DynApproxIdx.Main.Op) (i : ℕ) (o : DynApproxIdx.Main.Op) (h : σ[i]?=some o) :
    (editHistory σ (i+1)).length=(editHistory σ i).length+(if isEdit o then 1 else 0) := by
  unfold editHistory
  rw [List.take_add_one,h]
  simp only [Option.toList_some,List.filter_append,List.length_append]
  cases hb : isEdit o <;> simp [List.filter_cons,hb]

theorem histLe (σ : List DynApproxIdx.Main.Op) (i : ℕ) : (editHistory σ i).length ≤ i :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

/-- All nonzero cells: at most the registers, the counter, the windows and the counted cells. -/
theorem usedBound {w : ℕ} (c : Config w) (U inv M : ℕ) :
    usedCells c ≤ cellsIn c.mem (counted U inv M)+((129+2*M+8 : ℕ) : ℕ∞) := by
  have split := (native_count_cells_by_frame.2.1 w c.mem (counted U inv M))
  unfold usedCells
  rw [split]
  have sub : {a | a∈(counted U inv M)ᶜ ∧ c.mem a ≠ 0} ⊆
      ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ) := by
    intro a ⟨h,_⟩
    simp only [counted,Set.mem_compl_iff,Set.mem_setOf_eq,not_and,not_not] at h
    by_cases lo : 128 ≤ a
    · by_cases h2 : a=header+2
      · simp [h2]
      · simp [h lo h2]
    · simp;omega
  have hc : cellsIn c.mem (counted U inv M)ᶜ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := calc
    cellsIn c.mem (counted U inv M)ᶜ ≤ ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ).encard :=
        Set.encard_le_encard sub
    _ = ((insert (header+2) (Finset.range 128 ∪ windows U inv M)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := by
        have := (Finset.card_union_le (Finset.range 128) (windows U inv M)).trans
          (Nat.add_le_add (le_of_eq (Finset.card_range 128)) (windowCard U inv M))
        have := Finset.card_insert_le (header+2) (Finset.range 128 ∪ windows U inv M)
        exact_mod_cast (by omega : (insert (header+2) (Finset.range 128 ∪ windows U inv M)).card ≤ 129+2*M+8)
  exact add_le_add_right hc _

theorem solution : NativeFallbackLedgerQueryFloor.Spec := by
  intro levels power goodEdit goodQuery k σ w sc M X E N C floor image η good space budget i κ P v u next T
    fits direct notGood inImage room inv fb handoff
  obtain ⟨vPc,vIn,⟨vK,vLen,vCount⟩,_⟩:=inv
  obtain ⟨res,coinU,_⟩:=handoff
  obtain ⟨u4,u5,u6,rest⟩:=res
  simp only [direct] at rest
  obtain ⟨uPc,u0,uIn,uOut,uHeap⟩:=rest
  obtain ⟨U,inv',B,top,t,L,old,live,nN,nonempty,names,radixB,MU,roomTop,cells,growthE,editC,queryC,floorTop⟩:=fb
  let s : NatState:=⟨fun j=>(v.mem j).toNat,[],[]⟩
  have descInv := live.scale.2.1
  have scratchR := live.scale.2.2
  unfold descriptor at descInv
  have topInv : top ≤ inv' := by unfold width at roomTop;have := Nat.le_add_right top ((N-(editHistory σ i).length)*E);omega
  obtain ⟨⟨hσ,iN,NcapS⟩,_,⟨tM,_,_⟩,_,qfit,⟨kfit,_⟩,⟨_,wpos,gateW,hardW⟩⟩:=fits
  obtain ⟨pM,pWords,paths⟩:=qfit κ P rfl
  have heapU (j : ℕ) (lo : 128 ≤ j) : (observe u).mem j=s.mem j := by
    simp only [observe,s];rw [uHeap j lo];rfl
  have ready := native_rejected_live_query_ready sc U inv' B top k i t L old P T κ s (observe u) live topInv
    (by omega) (by change (textAt σ i).length < U;omega) kfit paths pWords
    (by simp only [s];change (v.mem (header+2)).toNat=i;exact vCount) (by omega) (by simpa [observe] using uIn)
    (by simpa [observe] using u0) (by simpa [observe,FixedScaleDispatch.tag] using u4) (by simpa [observe] using u5)
    (by simpa [observe] using u6) heapU
  have code := native_install_fixed_scale_residual_handlers levels power base
    (NativeInstallUpdateHandlers.updates (commitPc (startPc levels power)) goodEdit) goodQuery
  obtain ⟨t',out,tBound,answer,dPc,dComplete,dTime,dIn,dOut,dCount,dKeep,dPeak⟩:=
    native_run_rejected_hard_query sc w base B top (s.mem FixedScaleController.directory) inv' (pattern U inv')
      (snapshot U inv') (scratch U inv') k i (old.map SignatureArena.encode) L P T κ (observe u) ready hardW
      (machineOf levels power goodEdit goodQuery) η (hardPc levels power goodEdit) _ _ _ u uPc code
      ⟨fun _ _=>rfl,rfl,rfl⟩
  have vI : (v.mem (header+2)).toNat=i := vCount
  -- the query's transient cells are within the query cost
  have depth := native_raw_tree_depth_bound old live.sound.1
  rw [live.sound.2] at depth
  have depthM : 2*Nat.log 2 (T.length+1) ≤ NativeFallbackImage.depthBound M := by
    unfold NativeFallbackImage.depthBound
    exact Nat.mul_le_mul_left _ (Nat.log_mono_right (by change (textAt σ i).length+1 ≤ M+1;omega))
  have qSpace : NativeRejectedHardQuery.space base (old.map SignatureArena.encode) P T ≤ C := by
    refine le_trans ?_ queryC
    unfold NativeRejectedHardQuery.space NativeFallbackImage.queryCost NativeFallbackQueryHandler.ingressTime
      NativeSnapshotFallback.snapshotTime NativeRawSnapshot.work
    have hP : 4*P.length+13 ≤ 4*M+13 := by omega
    have hT : (4*NativeLetterIngress.treeDepth (old.map SignatureArena.encode)+8)*T.length+2 ≤
        (4*NativeFallbackImage.depthBound M+8)*M+2 := by
      have : T.length ≤ M := by change (textAt σ i).length ≤ M;omega
      have := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (depth.trans depthM)) 8) this
      omega
    gcongr
  -- the cells before the query
  have countedU : cellsIn u.mem (counted U inv' M)=cellsIn v.mem (counted U inv' M) :=
    native_count_cells_by_frame.2.2.1 w v.mem u.mem _ (fun a ha=>by rw [uHeap a ha.1];rfl)
  have usedU : usedCells u ≤ ((X+(editHistory σ i).length*E+(129+2*M+8) : ℕ) : ℕ∞) := by
    refine (usedBound u U inv' M).trans ?_
    rw [countedU]
    push_cast
    have c2 : cellsIn v.mem (counted U inv' M) ≤ (X : ℕ∞)+((editHistory σ i).length : ℕ∞)*(E : ℕ∞) := by exact_mod_cast cells
    exact add_le_add_left c2 _
  obtain ⟨done,early⟩:=completeFacts _ η u _ t' dComplete dTime
  -- protected cells
  have protect (j : ℕ) (lo : 128 ≤ j) (out : j∉windows U inv' M) :
      NativeRejectedHardQuery.Protected (pattern U inv') (snapshot U inv') (scratch U inv') P.length T.length j := by
    simp only [windows,Finset.mem_union,Finset.mem_Ico,not_or,not_and,not_lt] at out
    obtain ⟨⟨w1,w2⟩,w3⟩:=out
    have hT : T.length ≤ M := by change (textAt σ i).length ≤ M;omega
    refine ⟨lo,?_,?_,w3⟩
    · by_cases h : pattern U inv' ≤ j
      · exact .inr (by have := w1 h;omega)
      · exact .inl (by omega)
    · by_cases h : snapshot U inv' ≤ j
      · exact .inr (by have := w2 h;omega)
      · exact .inl (by omega)
  have lowProtect (j : ℕ) (lo : 128 ≤ j) (hi : j < inv'+U) :
      NativeRejectedHardQuery.Protected (pattern U inv') (snapshot U inv') (scratch U inv') P.length T.length j := by
    refine ⟨lo,.inl (by unfold pattern;omega),.inl (by unfold snapshot;omega),?_⟩
    simp [NativeRawSearchSpace.workspace,scratch];omega
  have sameText : textAt σ (i+1)=T := by
    rw [textAtSucc σ i _ hσ];rfl
  refine ⟨t',out,done,early,?_,?_,dOut,answer,fun g=>absurd g notGood⟩
  · intro j hj
    refine leRealOf ((dPeak j hj).2.trans ?_) room
    have := Nat.mul_le_mul_right E nN
    calc usedCells u+((NativeRejectedHardQuery.space base _ P T : ℕ) : ℕ∞)
        ≤ ((X+(editHistory σ i).length*E+(129+2*M+8) : ℕ) : ℕ∞)+(C : ℕ∞) := add_le_add usedU (ENat.natCast_le_natCast.mpr qSpace)
      _ ≤ ((129+X+N*E+2*M+8+C : ℕ) : ℕ∞) := by
        rw [←ENat.natCast_add];exact ENat.natCast_le_natCast.mpr (by nlinarith)
  · have keep (j : ℕ) (lo : 128 ≤ j) (hi : j < inv'+U) (nc : j≠header+2) :
        (run (machineOf levels power goodEdit goodQuery) η u t').mem j=v.mem j :=
      (dKeep j (lowProtect j lo hi) nc).trans (uHeap j lo)
    have hdrBound : header+3 < inv'+U := by simp [header];omega
    refine ⟨dPc,dIn,⟨?_,?_,?_⟩,inImage _ _ _ _ ?_⟩
    · rw [keep header (by simp [header]) (by omega) (by simp [header])];exact vK
    · rw [sameText,keep (header+3) (by simp [header]) hdrBound (by simp [header])];exact vLen
    · exact dCount
    · have hist : (editHistory σ (i+1)).length=(editHistory σ i).length := by
        rw [histLen σ i _ hσ];simp [isEdit]
      rw [hist]
      have sameCells : cellsIn (run (machineOf levels power goodEdit goodQuery) η u t').mem (counted U inv' M)=
          cellsIn v.mem (counted U inv' M) :=
        native_count_cells_by_frame.2.2.1 w _ _ _ (fun a ha=>
          (dKeep a (protect a ha.1 ha.2.2) ha.2.1).trans (uHeap a ha.1))
      refine ⟨U,inv',B,top,t,L,old,?_,nN,nonempty,names,radixB,MU,roomTop,?_,growthE,editC,queryC,?_⟩
      · rw [sameText]
        exact native_rejected_live_frame (cap sc) U inv' B top t L old T s _ live topInv
          (fun j lo hi nc=>by simp only [s];rw [keep j lo hi nc])
      · rw [sameCells];exact cells
      · exact floorTop
