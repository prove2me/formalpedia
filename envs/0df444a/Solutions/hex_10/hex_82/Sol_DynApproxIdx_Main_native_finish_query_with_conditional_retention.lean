-- Prove2me | solution 1 for DynApproxIdx.Main.native_finish_query_with_conditional_retention
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:15:37.175475+00:00
-- url     : https://prove2.me/submissions/af814edb-887b-41b1-93a7-085ae67c0779

import Definitions.hex_af.hex_9c.Def_DynApproxIdx_Main_NativeFinishPreparedQuery
import Theorems.hex_d6.hex_e2.Thm_DynApproxIdx_Main_native_seal_query_parse_and_record_rejection
import Theorems.hex_16.hex_06.Thm_DynApproxIdx_Main_native_select_rejected_query_path
import Theorems.hex_3d.hex_a6.Thm_DynApproxIdx_Main_native_run_exact_fallback_on_retained_pattern
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeFinishParsedQuery
open DynApproxIdx.Main.NativePermanentEditLayout (inverse start)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern scratch)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.TemporarySideJournal (observe)
open DynApproxIdx.Main.NativeLetterIngress (rootAt inverseAt)
set_option maxHeartbeats 2600000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem observed {w : ℕ} (c : Config w) : Matches (observe c) (view c) :=
  ⟨fun _ _=>rfl,rfl,rfl⟩

theorem solution : NativeFinishPreparedQuery.Spec := by
  intro σ w U H B top root row pop k pc x names pat text κ P η c fast ready width wide gateWide searchWide entry here
  let R:=cap σ
  let s:=observe c
  let bad : Bool:=decide (1 < pop)
  unfold NativeFinishParsedQuery.code at here
  simp only [List.append_assoc] at here
  have firstAt := leftAt here
  have tailAt := afterAt here
  rw [blen] at tailAt
  change At P (routeAt pc) _ at tailAt
  have gateAt := leftAt tailAt
  have afterGate := afterAt tailAt
  have sizeGate : routeAt pc+(NativeFallbackGate.code flagCell (routeAt pc) (lateAt pc fast)).length=goodAt pc := by
    simp [goodAt,NativeFallbackGate.accepted,NativeFallbackGate.code,NativeFallbackGate.branchCode,blen,Nat.add_assoc]
  rw [sizeGate] at afterGate
  have lateCode := afterAt afterGate
  change At P (lateAt pc fast) _ at lateCode
  obtain ⟨a,u,aBound,terminal,flag,frame,success,ui,uo,heapU⟩:=native_seal_query_parse_and_record_rejection.1
    R U H root row pop pat.length (2+κ.code) text.length k s ready.sealReady
  obtain ⟨t,tBound,pc₁,rel,early₁,peak₁⟩:=native_command_link sealCmd native_seal_query_parse_and_record_rejection.2
    σ w wide s u a terminal P η pc c entry firstAt (observed c)
  let c₁:=run P η c t
  have flagFit : flagCell<R := by obtain ⟨low,_,_,_,_⟩:=ready.sealReady.room;change 140<R;omega
  have actualFlag : u.mem flagCell=(if bad then 1 else 0) := by
    by_cases h : 1 < pop <;> simpa [bad,h] using flag
  obtain ⟨v,vBound,pc₂,vi,vo,heap₂,early₂,peak₂⟩:=native_select_rejected_query_path σ w flagCell (routeAt pc) (lateAt pc fast)
    bad P η c₁ u (by decide) flagFit width gateWide pc₁ gateAt rel actualFlag
  let c₂:=run P η c₁ v
  have endPrefix : run P η c (t+v)=c₂ := consecutive P η c t v
  have pBudget : t+v ≤ controlTime := by
    unfold controlTime
    have mul := Nat.mul_le_mul_left (sealCmd.emit.size+2) aBound
    exact Nat.add_le_add (tBound.trans mul) vBound
  have prefixInput : c₂.input=c.input := vi.trans (rel.input.trans ui)
  have prefixOutput : c₂.output=c.output := vo.trans (rel.output.trans uo)
  have earlyPrefix (j : ℕ) (jLo : j<t+v) : ¬IsCompleted P (run P η c j) := by
    by_cases old : j<t
    · exact (early₁ j old).2.2
    · rw [show j=t+(j-t) by omega,consecutive];exact early₂ _ (by omega)
  have peakPrefix (j : ℕ) (jLo : j ≤ t+v) :
      (run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j) ≤ usedCells c+(controlTime : ℕ) := by
    by_cases old : j ≤ t
    · exact ⟨(peak₁ j old).1,(peak₁ j old).2.trans (add_le_add_right
        (ENat.natCast_le_natCast.mpr (by omega : j ≤ controlTime)) _)⟩
    · rw [show j=t+(j-t) by omega,consecutive]
      have h := peak₂ _ (by omega : j-t ≤ v)
      refine ⟨h.1.trans (peak₁ _ le_rfl).1,h.2.trans ?_⟩
      have q : t+NativeFallbackGate.allowance flagCell ≤ controlTime := by
        unfold controlTime
        have mul:=Nat.mul_le_mul_left (sealCmd.emit.size+2) aBound
        exact Nat.add_le_add_right (tBound.trans mul) _
      calc
        _ ≤ (usedCells c+(t : ℕ))+(NativeFallbackGate.allowance flagCell : ℕ) := add_le_add_left (peak₁ t le_rfl).2 _
        _ = usedCells c+(t+NativeFallbackGate.allowance flagCell : ℕ) := by rw [ENat.natCast_add,add_assoc]
        _ ≤ _ := add_le_add_right (ENat.natCast_le_natCast.mpr q) _
  by_cases reject : 1 < pop
  · let inv:=inverse U H
    let d:=observe c₂
    have rejectedAt : c₂.pc=lateAt pc fast := by simpa [bad,reject] using pc₂
    have keepState (j : ℕ) (loc : Outside 64 j) (p : j≠7) (q : j≠8) : d.mem j=u.mem j :=
      (congrArg BitVec.toNat (heap₂ j loc p q)).trans (rel.mem j loc)
    have persistent (j : ℕ) (hi : 149 ≤ j) : d.mem j=s.mem j :=
      (keepState j (.inr (by omega)) (by omega) (by omega)).trans
        (heapU j (by omega) (by change j≠140;omega) (.inr (.inr (by change 149 ≤ j;omega))))
    have invLow : 149 ≤ inv := by
      have bound := ready.sealReady.scale
      have h : 96*U ≤ start U H := Nat.mul_le_mul_right _ (by omega)
      unfold inv inverse
      omega
    obtain ⟨config,mAt,kindAt,nAt,kAt⟩:=frame reject
    have fixedConfig : wordsAt d.mem base (NativeEnterRejectedMode.config U inv root) := by
      intro i hi
      have g : 128 ≤ base+i := by change 128 ≤ 141+i;omega
      rw [keepState _ (.inr g) (by omega) (by omega)]
      exact config i hi
    have liveTree : rootAt B R top d root x ∧ NativeLetterIngress.highAt d root x := by
      cases x with
      | none => exact ⟨ready.tree,ready.treeHigh⟩
      | some x =>
        obtain ⟨tree,roots⟩:=native_preserve_signature_heap_frame B R top 161 B top root s d x ready.tree le_rfl le_rfl ready.treeHigh
          (fun j low _=>persistent j (by omega))
        refine ⟨tree,?_⟩
        change ∀j∈SignatureProvenance.roots d.mem root x,161 ≤ j
        rw [roots]
        exact ready.treeHigh
    obtain ⟨smaller,lex,patFit,textFit⟩:=ready.bounds
    have fallback : NativeRunStoredFallback.Input R U B top inv root k x names pat text κ d := by
      refine ⟨⟨⟨ready.sealReady.scale,by omega,smaller,lex,patFit,textFit,ready.sealReady.regions.2⟩,
        ⟨ready.sealReady.room.2.2.2.2,ready.sealReady.queries.2.2.2,ready.paths⟩,fixedConfig,liveTree.1,liveTree.2,
        ready.spelling,?_,ready.rawWords,?_,rfl⟩,?_⟩
      · intro i l look
        exact (persistent _ (by omega)).trans (ready.vocabulary i l look)
      · exact ⟨(keepState _ (.inl (by decide)) (by decide) (by decide)).trans mAt,
          (keepState _ (.inl (by decide)) (by decide) (by decide)).trans kindAt,
          (keepState _ (.inl (by decide)) (by decide) (by decide)).trans nAt,
          (keepState _ (.inl (by decide)) (by decide) (by decide)).trans kAt⟩
      · intro i hi
        exact (persistent _ (by unfold pattern;omega)).trans (ready.retained reject i hi)
    obtain ⟨cost,out,costB,correct,leave,inp,opt,heap,early₃,peak₃⟩:=
      native_run_exact_fallback_on_retained_pattern σ w U B top inv root k x names pat text κ d fallback searchWide
        P η (lateAt pc fast) c₂ rejectedAt lateCode (observed c₂)
    have final : run P η c ((t+v)+cost)=run P η c₂ cost := by rw [consecutive,endPrefix]
    refine ⟨(t+v)+cost,?_,?_,?_,?_,?_⟩
    · rw [if_pos reject]
      exact Nat.add_le_add pBudget costB
    · rw [final,Outcome,if_pos reject]
      exact ⟨leave,out,opt.trans (congrArg (·++out) prefixOutput),correct⟩
    · rw [final]
      exact inp.trans prefixInput
    · intro j small
      by_cases old : j<t+v
      · exact earlyPrefix j old
      · rw [show j=(t+v)+(j-(t+v)) by omega,consecutive,endPrefix]
        exact early₃ _ (by omega)
    · intro j small
      rw [if_pos reject]
      by_cases old : j ≤ t+v
      · obtain ⟨coin,peak⟩:=peakPrefix j old
        exact ⟨coin,peak.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by omega)) _)⟩
      · rw [show j=(t+v)+(j-(t+v)) by omega,consecutive,endPrefix]
        obtain ⟨coin,peak⟩:=peak₃ _ (by omega : j-(t+v) ≤ cost)
        have before := peakPrefix (t+v) le_rfl
        rw [endPrefix] at before
        refine ⟨coin.trans before.1,peak.trans ?_⟩
        calc
          _ ≤ (usedCells c+(controlTime : ℕ))+(NativeRunStoredFallback.entryTime+NativeSnapshotFallback.snapshotTime x text.length+136 : ℕ) :=
            add_le_add_left before.2 _
          _ = _ := by simp only [ENat.natCast_add,add_assoc]
  · have good : c₂.pc=goodAt pc := by simpa [bad,reject,goodAt] using pc₂
    refine ⟨t+v,by simpa [reject] using pBudget,?_,endPrefix ▸ prefixInput,earlyPrefix,?_⟩
    · rw [Outcome,if_neg reject,endPrefix]
      refine ⟨good,prefixOutput,?_⟩
      intro i loc keep
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at keep
      exact (heap₂ i loc keep.1 keep.2.1).trans (BitVec.eq_of_toNat_eq
        ((rel.mem i loc).trans (success (by omega) i keep.2.2)))
    · intro j small
      simpa [reject] using peakPrefix j small
