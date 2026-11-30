-- Prove2me | Definitions.hex_cb.hex_21.Def_ADDN_P02_02
-- name    : ADDN_P02_02
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:24:00.713517+00:00
-- url     : https://prove2.me/theorems/cb217736-9806-5429-b79c-389f92d781d8
-- title:
--   ADDN library part P02-2
-- statement:
--   Part 2 of segment `P02` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackEncodingIncomingLoop`, `Counting.StackEncodingIncomingPrefixSpec`, `Counting.StackEncodingIncomingPrefix`, `Counting.StackDagIncomingCanonical`, `Counting.StackDagIncomingOrdered`, `Counting.StackDagRedLoop`, `Counting.StackDagRedPrefix`, `Counting.StackDagIncomingFull`, `Counting.StackDagNodeInitial`, `Counting.StackDagParentClean` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ADDN_P02_01`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_c3.hex_5f.Def_ADDN_P02_01

section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def incomingScanStore (extra : Nat) (w : IncomingWorkspace extra) (store : Store (extra+8))
    (tail firstTail : List Bool) (result : IncomingScanResult) : Store (extra+8) :=
  Function.update (Function.update (Function.update (Function.update store (w 0) result.suffix)
    (w 1) (result.accepted::tail)) (w 7) result.previous) (w 9) (result.first::firstTail)
theorem incomingScanStore_overwrite (extra : Nat) (w : IncomingWorkspace extra) (store : Store (extra+8))
    (tail firstTail : List Bool) (a b : IncomingScanResult) :
    incomingScanStore extra w (incomingScanStore extra w store tail firstTail a) tail firstTail b=
      incomingScanStore extra w store tail firstTail b := by
  funext r
  by_cases h0 : r=w 0 <;> by_cases h1 : r=w 1 <;> by_cases h7 : r=w 7 <;> by_cases h9 : r=w 9 <;>
    simp [incomingScanStore,h0,h1,h7,h9]
theorem incomingScanStore_update_other (extra : Nat) (w : IncomingWorkspace extra)
    (counter : Fin (extra+10)) (different : ∀ i,counter≠w i) (store : Store (extra+8))
    (tail firstTail bits : List Bool) (result : IncomingScanResult) :
    Function.update (incomingScanStore extra w store tail firstTail result) counter bits=
      incomingScanStore extra w (Function.update store counter bits) tail firstTail result := by
  funext r
  by_cases h : r=counter
  · subst r; simp [incomingScanStore,different]
  · simp [incomingScanStore,Function.update_apply,h]
theorem incomingLoop_executes (extra : Nat) (w : IncomingWorkspace extra)
    (counter : Fin (extra+10)) (different : ∀ i,counter≠w i)
    (bits : List Bool) (store : Store (extra+8)) (accepted first : Bool) (tail firstTail : List Bool)
    (status : store (w 1)=accepted::tail) (firstStatus : store (w 9)=first::firstTail)
    (empty : ∀ i∈({2,3,4,5,6}:Finset (Fin 10)),store (w i)=[])
    (counterValue : store counter=bits) (limit : Nat)
    (inputBound : (store (w 0)).length≤limit) (previousBound : (store (w 7)).length≤limit) :
    ∃ time ≤ bits.length*(100*(2*limit+(store (w 8)).length+1)+2)+1,
      Executes (forEach counter (incomingItem extra w)) store time
        (incomingScanStore extra w (Function.update store counter []) tail firstTail
          (scanIncoming (store (w 8)) bits.length (store (w 0)) (store (w 7)) first accepted)) := by
  induction bits generalizing store accepted first with
  | nil =>
      have unchanged : incomingScanStore extra w (Function.update store counter []) tail firstTail
          (scanIncoming (store (w 8)) 0 (store (w 0)) (store (w 7)) first accepted)=store := by
        rw [←counterValue,Function.update_eq_self]
        funext r
        by_cases h9 : r=w 9
        · subst r; simp [incomingScanStore,scanIncoming,firstStatus]
        · by_cases h7 : r=w 7
          · subst r; simp [incomingScanStore,scanIncoming,h9]
          · by_cases h1 : r=w 1
            · subst r; simp [incomingScanStore,scanIncoming,h9,h7,status]
            · by_cases h0 : r=w 0 <;> simp [incomingScanStore,scanIncoming,h9,h7,h1,h0]
      obtain ⟨ran,halted⟩:=repeat_empty counter (incomingItem extra w) store counterValue
      exact ⟨1,by simp,⟨⟨1,store⟩,ran,halted,unchanged.symm⟩⟩
  | cons bit bits ih =>
      let consumed:=Function.update store counter bits
      have consumedAt (i : Fin 10) : consumed (w i)=store (w i) := by simp [consumed,Ne.symm (different i)]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=incomingItem_executes extra w consumed
        accepted first tail firstTail (by rw [consumedAt];exact status) (by rw [consumedAt];exact firstStatus)
        (by intro i hi;rw [consumedAt];exact empty i hi)
      let parsed:=parsePair (store (w 0))
      let item:IncomingScanResult:=⟨parsed.suffix,parsed.first,false,
        accepted && incomingPayloadCheck (store (w 8)) (store (w 7)) first parsed⟩
      let middle:=incomingScanStore extra w consumed tail firstTail item
      have itemStore : incomingItemStore extra w consumed accepted first tail firstTail=middle := by
        simp only [incomingItemStore,consumedAt,middle,incomingScanStore,item,parsed]
      rw [itemStore] at bodyStore
      have next0 : middle (w 0)=parsed.suffix := by simp [middle,incomingScanStore,w.injective.eq_iff,item]
      have next7 : middle (w 7)=parsed.first := by simp [middle,incomingScanStore,w.injective.eq_iff,item]
      have next8 : middle (w 8)=store (w 8) := by simp [middle,incomingScanStore,w.injective.eq_iff,consumedAt]
      have nextStatus : middle (w 1)=item.accepted::tail := by simp [middle,incomingScanStore,w.injective.eq_iff]
      have nextFirst : middle (w 9)=false::firstTail := by simp [middle,incomingScanStore,item]
      have nextCounter : middle counter=bits := by simp [middle,incomingScanStore,different,consumed]
      have nextEmpty (i : Fin 10) (hi : i∈({2,3,4,5,6}:Finset (Fin 10))) : middle (w i)=[] := by
        have a : i≠0 ∧ i≠1 ∧ i≠7 ∧ i≠9 := by fin_cases i <;> simp_all
        simpa only [middle,incomingScanStore,Function.update_of_ne (w.injective.ne a.2.2.2),
          Function.update_of_ne (w.injective.ne a.2.2.1),Function.update_of_ne (w.injective.ne a.2.1),
          Function.update_of_ne (w.injective.ne a.1),consumedAt] using empty i hi
      have parsedBound:=parsePair_length_bound (store (w 0))
      change parsed.first.length+parsed.second.length+parsed.suffix.length≤(store (w 0)).length at parsedBound
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle item.accepted false
        nextStatus nextFirst nextEmpty nextCounter (by rw [next0];omega) (by rw [next7];omega)
      have firstRun:=repeat_iteration counter (incomingItem extra w) store bit bits counterValue
        bodyTime finishBody bodyRun bodyHalt
      have combined : incomingScanStore extra w (Function.update middle counter []) tail firstTail
          (scanIncoming (middle (w 8)) bits.length (middle (w 0)) (middle (w 7)) false item.accepted)=
          incomingScanStore extra w (Function.update store counter []) tail firstTail
            (scanIncoming (store (w 8)) (bit::bits).length (store (w 0)) (store (w 7)) first accepted) := by
        rw [next0,next7,next8]
        change incomingScanStore extra w
          (Function.update (incomingScanStore extra w consumed tail firstTail item) counter []) tail firstTail _=_
        rw [incomingScanStore_update_other extra w counter different,
          incomingScanStore_overwrite]
        simp only [consumed,Function.update_idem,List.length_cons,scanIncoming,item,parsed]
      refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,tailHalt,tailStore.trans combined⟩⟩
      · simp only [consumedAt] at bodyBound
        rw [next8] at tailBound
        simp only [List.length_cons]
        have limited : bodyTime≤100*(2*limit+(store (w 8)).length+1) := by omega
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
def incomingPrefixResult (bound input previous : List Bool) (first accepted : Bool) : IncomingScanResult :=
  scanIncoming bound (listCount input) (unframeSuffix input) previous first (accepted && listHeaderAccepted input)
theorem incomingPrefix_sound (bound input previous : List Bool) (first accepted : Bool)
    (valid : (incomingPrefixResult bound input previous first accepted).accepted=true) :
    accepted=true ∧ ∃ edges : List (Nat × Nat),
      (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++
        (incomingPrefixResult bound input previous first accepted).suffix=input ∧
      incomingCheck (Encoding.value bound) (incomingPrevious previous first) edges=true := by
  have start:=scanIncoming_status bound (listCount input) (unframeSuffix input) previous first
    (accepted && listHeaderAccepted input) valid
  have flags : accepted=true ∧ listHeaderAccepted input=true := by simpa only [Bool.and_eq_true] using start
  obtain ⟨edges,length,split,checked⟩:=scanIncoming_sound bound (listCount input) (unframeSuffix input)
    previous first (accepted && listHeaderAccepted input) valid
  refine ⟨flags.1,edges,?_,checked⟩
  change (Encoding.natural.encode edges.length++Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges)++_=input
  rw [length,List.append_assoc,incomingPrefixResult,split,←listHeaderAccepted_sound input flags.2]
theorem incomingPrefix_complete (bound previous : List Bool) (first : Bool)
    (edges : List (Nat × Nat)) (suffix : List Bool)
    (valid : incomingCheck (Encoding.value bound) (incomingPrevious previous first) edges=true) :
    (incomingPrefixResult bound
      ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++suffix)
      previous first true).accepted=true := by
  let codec:=Encoding.product Encoding.natural Encoding.natural
  let input:=(Encoding.list codec).encode edges++suffix
  have parsed : Encoding.unframe input=some (edges.length.bits,Encoding.sequence codec edges++suffix) := by
    change Encoding.unframe ((Encoding.frame edges.length.bits++Encoding.sequence codec edges)++suffix)=_
    rw [List.append_assoc,Encoding.unframe_frame]
  have positive (edge : Nat × Nat) : 0<(codec.encode edge).length := by
    simp only [codec,Encoding.product,List.length_append,Encoding.natural_length]
    omega
  have count : listCount input=edges.length := by
    simp only [listCount,unframePayload,unframeSuffix,parsed,Option.map_some,Option.getD_some]
    rw [countRun_natural _ _ _ (by omega),Nat.zero_add,Nat.min_eq_right]
    have countBound:=VerifiedParser.sequence_count_le positive edges
    simpa only [List.length_append] using countBound.trans (Nat.le_add_right _ _)
  have header : listHeaderAccepted input=true := by
    simp only [listHeaderAccepted,unframePayload,parsed,count,Option.map_some,Option.getD_some,Option.isSome_some]
    simp [Encoding.natural]
  change (incomingPrefixResult bound input previous first true).accepted=true
  simp only [incomingPrefixResult,count,header,Bool.true_and,unframeSuffix,parsed,Option.map_some,Option.getD_some]
  exact scanIncoming_complete bound previous first edges suffix valid
theorem incomingPrefix_accept_iff (bound input previous : List Bool) (first : Bool) :
    (incomingPrefixResult bound input previous first true).accepted=true ↔
      ∃ edges : List (Nat × Nat),∃ suffix,
        (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++suffix=input ∧
        incomingCheck (Encoding.value bound) (incomingPrevious previous first) edges=true := by
  constructor
  · intro accepted
    obtain ⟨_,edges,split,checked⟩:=incomingPrefix_sound bound input previous first true accepted
    exact ⟨edges,_,split,checked⟩
  · rintro ⟨edges,suffix,rfl,valid⟩
    exact incomingPrefix_complete bound previous first edges suffix valid
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev FullIncomingWorkspace (extra : Nat) := Fin 20 ↪ Fin (extra+20)
def incomingHeaderRoles (extra : Nat) (w : FullIncomingWorkspace extra) : FullListWorkspace (extra+3) :=
  ⟨fun i=>w ⟨i.val,by omega⟩,fun a b h=>Fin.ext (congrArg (fun i : Fin 20=>i.val) (w.injective h))⟩
def incomingBodyRoles (extra : Nat) (w : FullIncomingWorkspace extra) : IncomingWorkspace (extra+10) :=
  ⟨fun i=>w (![0,1,7,9,8,10,3,17,18,19] i),fun a b h=>by
    have equal:=w.injective h; fin_cases a <;> fin_cases b <;> simp_all⟩
def incomingPrefix (extra : Nat) (w : FullIncomingWorkspace extra) : Routine (extra+18) :=
  sequence (listHeaderRoutine (extra+3) (incomingHeaderRoles extra w))
    (sequence (ofProgram (combineFlagsProgram (extra+18) (w 1)))
      (sequence (clear (w 3)) (forEach (w 4) (incomingItem (extra+10) (incomingBodyRoles extra w)))))
theorem incomingPrefix_executes (extra : Nat) (w : FullIncomingWorkspace extra)
    (store : Store (extra+18)) (accepted first : Bool) (tail firstTail : List Bool)
    (status : store (w 1)=accepted::tail) (firstStatus : store (w 19)=first::firstTail)
    (empty : ∀ i : Fin 20,2≤ i.val → i.val≤16 → store (w i)=[]) :
    ∃ time ≤ 2500*((store (w 0)).length+(store (w 17)).length+(store (w 18)).length+1)^3,
      Executes (incomingPrefix extra w) store time
        (incomingScanStore (extra+10) (incomingBodyRoles extra w) store tail firstTail
          (incomingPrefixResult (store (w 18)) (store (w 0)) (store (w 17)) first accepted)) := by
  have ne (i j : Fin 20) (h : i≠j) : w i≠w j := fun eq=>h (w.injective eq)
  have headEmpty (i : Fin 17) (hi : i∈({2,3,4,5,8,11,12,13,14,15,16} : Finset (Fin 17))) :
      store (incomingHeaderRoles extra w i)=[] := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply empty <;> decide
  obtain ⟨t1,b1,r1⟩:=listHeader_executes (extra+3) (incomingHeaderRoles extra w) store headEmpty
  let s1:=listHeaderStore (extra+3) (incomingHeaderRoles extra w) store
  let input:=store (w 0)
  have h1 : s1 (w 1)=listHeaderAccepted input::accepted::tail := by
    simp [s1,listHeaderStore,incomingHeaderRoles,w.injective.eq_iff,input,status]
  have r2:=combineFlags_executes (extra+18) (w 1) s1 accepted (listHeaderAccepted input) tail h1
  let s2:=Function.update s1 (w 1) ((accepted && listHeaderAccepted input)::tail)
  have header : s2 (w 3)=Encoding.frame (unframePayload input) := by
    simp [s2,s1,listHeaderStore,incomingHeaderRoles,w.injective.eq_iff,input]
  have r3:=clear_executes (w 3) s2
  rw [header] at r3
  let s3:=Function.update s2 (w 3) []
  have boundStore : s3 (w 18)=store (w 18) := by
    simp [s3,s2,s1,listHeaderStore,incomingHeaderRoles,w.injective.eq_iff]
  have previousStore : s3 (w 17)=store (w 17) := by
    simp [s3,s2,s1,listHeaderStore,incomingHeaderRoles,w.injective.eq_iff]
  have sourceStore : s3 (w 0)=unframeSuffix input := by
    simp [s3,s2,s1,listHeaderStore,incomingHeaderRoles,w.injective.eq_iff,input]
  have counterDistinct : ∀ i,w 4≠incomingBodyRoles extra w i := by
    intro i h
    have equal:=w.injective h
    fin_cases i <;> simp at equal
  have itemEmpty (i : Fin 10) (hi : i∈({2,3,4,5,6}:Finset (Fin 10))) :
      s3 (incomingBodyRoles extra w i)=[] := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      simp [s3,s2,s1,listHeaderStore,incomingHeaderRoles,incomingBodyRoles,w.injective.eq_iff,empty]
  have sourceBound := unframe_suffix_length input
  obtain ⟨t4,b4,r4⟩:=incomingLoop_executes (extra+10) (incomingBodyRoles extra w) (w 4) counterDistinct
    (List.replicate (listCount input) true) s3 (accepted && listHeaderAccepted input) first tail firstTail
    (by simp [s3,s2,incomingBodyRoles,w.injective.eq_iff])
    (by simpa [s3,s2,s1,listHeaderStore,incomingHeaderRoles,incomingBodyRoles,w.injective.eq_iff] using firstStatus)
    itemEmpty
    (by simp [s3,s2,s1,listHeaderStore,incomingHeaderRoles,w.injective.eq_iff,input])
    (input.length+(store (w 17)).length)
    (by change (s3 (w 0)).length≤_;rw [sourceStore];omega)
    (by change (s3 (w 17)).length≤_;rw [previousStore];omega)
  simp only [List.length_replicate] at b4 r4
  change Executes (forEach (w 4) (incomingItem (extra+10) (incomingBodyRoles extra w))) s3 t4
    (incomingScanStore (extra+10) (incomingBodyRoles extra w) (Function.update s3 (w 4) []) tail firstTail
      (scanIncoming (s3 (w 18)) (listCount input) (s3 (w 0)) (s3 (w 17)) first
        (accepted && listHeaderAccepted input))) at r4
  rw [boundStore,sourceStore,previousStore] at r4
  have restoreAll (result : IncomingScanResult) :
      incomingScanStore (extra+10) (incomingBodyRoles extra w) (Function.update s3 (w 4) []) tail firstTail result=
      incomingScanStore (extra+10) (incomingBodyRoles extra w) store tail firstTail result := by
    funext r
    change (Function.update (Function.update (Function.update (Function.update
      (Function.update s3 (w 4) []) (w 0) result.suffix) (w 1) (result.accepted::tail))
      (w 17) result.previous) (w 19) (result.first::firstTail)) r =
      (Function.update (Function.update (Function.update (Function.update store
        (w 0) result.suffix) (w 1) (result.accepted::tail)) (w 17) result.previous)
        (w 19) (result.first::firstTail)) r
    dsimp only [s3,s2,s1,listHeaderStore]
    by_cases h0 : r=w 0 <;> by_cases h1' : r=w 1 <;> by_cases h3 : r=w 3 <;> by_cases h4 : r=w 4 <;>
      by_cases h17 : r=w 17 <;> by_cases h19 : r=w 19 <;>
      simp [listHeaderStore,incomingHeaderRoles,h0,h1',h3,h4,h17,h19,w.injective.eq_iff,empty]
  rw [restoreAll] at r4
  have composed:=r1.sequence (r2.sequence (r3.sequence r4))
  refine ⟨_,?_,composed⟩
  change t1≤1800*(input.length+1)^3 at b1
  change t4≤listCount input*(100*(2*(input.length+(store (w 17)).length)+(s3 (w 18)).length+1)+2)+1 at b4
  rw [boundStore] at b4
  have countBound:=(listCount_le input).trans sourceBound
  let Q:=input.length+(store (w 17)).length+(store (w 18)).length+1
  have cubic : (input.length+1)^3≤Q^3 := Nat.pow_le_pow_left (by omega) 3
  have square : Q^2≤Q^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : Q≤Q^3 := Nat.le_self_pow (by decide : 3≠0) Q
  have positiveQ : 1≤Q := by omega
  have oneInput : input.length≤Q := by omega
  have iterations : listCount input≤Q := by omega
  have perIteration : 100*(2*(input.length+(store (w 17)).length)+(store (w 18)).length+1)+2≤202*Q := by omega
  have product := Nat.mul_le_mul iterations perIteration
  have loop : t4≤202*Q^2+1 := by nlinarith
  have payload:=unframe_payload_length input
  rw [Encoding.frame_length]
  change _≤2500*Q^3
  have payloadQ : (unframePayload input).length≤Q := by omega
  nlinarith
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
 theorem scanIncoming_canonical (bound previous : List Bool) (first accepted : Bool)
    (edges : List (Nat×Nat)) (suffix : List Bool) :
    let result:=scanIncoming bound edges.length
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix) previous first accepted
    result.suffix=suffix ∧
      result.accepted=(accepted && incomingCheck (Encoding.value bound) (incomingPrevious previous first) edges) := by
  induction edges generalizing previous first accepted with
  | nil=>simp [scanIncoming,Encoding.sequence,incomingCheck]
  | cons edge edges ih=>
    rcases edge with ⟨index,count⟩
    let rest:=Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix
    have parsed : parsePair ((Encoding.product Encoding.natural Encoding.natural).encode (index,count)++rest)=
        ⟨index.bits,count.bits,rest,true⟩:=parsePair_frames _ _ _
    have item : incomingPayloadCheck bound previous first ⟨index.bits,count.bits,rest,true⟩=
        (decide (0<count) && decide (index<Encoding.value bound) &&
          (incomingPrevious previous first).all (fun p=>decide (p< index))) := by
      apply Bool.eq_iff_iff.mpr
      have result:=incomingPayloadCheck_frames bound previous first index count rest
      rw [parsed] at result
      simpa only [Bool.and_eq_true,decide_eq_true_eq,Option.all_eq_true,Option.mem_def,and_assoc] using result
    have tail:=ih index.bits false (accepted && incomingPayloadCheck bound previous first
      ⟨index.bits,count.bits,rest,true⟩)
    simp only [List.length_cons,Encoding.sequence,List.append_assoc,scanIncoming]
    change (scanIncoming bound edges.length (parsePair _).suffix (parsePair _).first false _).suffix=suffix ∧ _
    rw [parsed]
    refine ⟨tail.1,?_⟩
    rw [tail.2,item]
    simp only [incomingPrevious,Bool.false_eq_true,↓reduceIte,Encoding.value_bits,incomingCheck,Bool.and_assoc]
 theorem incomingPrefix_canonical (bound : Nat) (accepted : Bool) (edges : List (Nat×Nat))
    (suffix : List Bool) :
    let result:=incomingPrefixResult bound.bits
      ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++suffix) [] true accepted
    result.suffix=suffix ∧ result.accepted=(accepted && incomingCheck bound none edges) := by
  have positive (edge : Nat×Nat) : 0<((Encoding.product Encoding.natural Encoding.natural).encode edge).length:=by
    simp [Encoding.product,Encoding.natural_length]
  obtain ⟨rest,count,header⟩:=listHeader_natural (Encoding.product Encoding.natural Encoding.natural) positive edges suffix
  dsimp only
  simp only [incomingPrefixResult,rest,count,header,Bool.and_true]
  simpa only [Encoding.value_bits,incomingPrevious,↓reduceIte] using
    scanIncoming_canonical bound.bits [] true accepted edges suffix
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def orderedIncomingPrefix (extra : Nat) (w : FullIncomingWorkspace extra) : Routine (extra+18):=
  sequence (pushBit (w 19) true)
    (sequence (incomingPrefix extra w) (sequence (clear (w 17)) (clear (w 19))))
def orderedIncomingStore (extra : Nat) (w : FullIncomingWorkspace extra) (store : Store (extra+18))
    (accepted : Bool) (tail : List Bool) (bound : Nat) (edges : List (Nat×Nat)) (suffix : List Bool) :=
  Function.update (Function.update store (w 0) suffix) (w 1) ((accepted && incomingCheck bound none edges)::tail)
theorem orderedIncomingPrefix_executes (extra : Nat) (w : FullIncomingWorkspace extra)
    (store : Store (extra+18)) (accepted : Bool) (tail : List Bool)
    (status : store (w 1)=accepted::tail)
    (empty : ∀ i : Fin 20,2≤ i.val → i.val≤17 → store (w i)=[])
    (firstEmpty : store (w 19)=[]) (bound : Nat) (boundEq : store (w 18)=bound.bits)
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (input : store (w 0)=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++suffix) :
    ∃ time ≤ 2520*((store (w 0)).length+bound.size+1)^3,
      Executes (orderedIncomingPrefix extra w) store time
        (orderedIncomingStore extra w store accepted tail bound edges suffix) := by
  have ne (i j : Fin 20) (different : i≠j) : w i≠w j:=fun eq=>different (w.injective eq)
  have initialized:=pushBit_executes (w 19) true store
  rw [firstEmpty] at initialized
  let ready:=Function.update store (w 19) [true]
  have readyEmpty (i : Fin 20) (lower : 2≤ i.val) (upper : i.val≤16) : ready (w i)=[] := by
    have different : i≠19:=by intro eq;subst i;norm_num at upper
    simp [ready,ne i 19 different,empty i lower (by omega)]
  obtain ⟨checkTime,checkBound,checkRun⟩:=incomingPrefix_executes extra w ready accepted true tail []
    (by simp [ready,ne 1 19 (by decide),status]) (by simp [ready]) readyEmpty
  let result:=incomingPrefixResult bound.bits (store (w 0)) [] true accepted
  let checked:=incomingScanStore (extra+10) (incomingBodyRoles extra w) ready tail [] result
  have checkResult : incomingScanStore (extra+10) (incomingBodyRoles extra w) ready tail []
      (incomingPrefixResult (ready (w 18)) (ready (w 0)) (ready (w 17)) true accepted)=checked := by
    simp [checked,result,ready,ne 18 19 (by decide),ne 0 19 (by decide),ne 17 19 (by decide),boundEq,empty]
  rw [checkResult] at checkRun
  have canonical : result.suffix=suffix ∧ result.accepted=(accepted && incomingCheck bound none edges):=by
    dsimp [result]
    rw [input]
    exact incomingPrefix_canonical bound accepted edges suffix
  have previousValue : checked (w 17)=result.previous:=by
    simp [checked,incomingScanStore,incomingBodyRoles,w.injective.eq_iff]
  have previousClear:=clear_executes (w 17) checked
  rw [previousValue] at previousClear
  let middle:=Function.update checked (w 17) []
  have firstValue : middle (w 19)=[result.first]:=by
    simp [middle,checked,incomingScanStore,incomingBodyRoles,w.injective.eq_iff]
  have firstClear:=clear_executes (w 19) middle
  rw [firstValue] at firstClear
  have final : Function.update middle (w 19) []=orderedIncomingStore extra w store accepted tail bound edges suffix:=by
    funext r
    by_cases r19 : r=w 19
    · subst r;simp [orderedIncomingStore,w.injective.eq_iff,firstEmpty]
    · by_cases r17 : r=w 17
      · subst r;simp [middle,orderedIncomingStore,w.injective.eq_iff,empty]
      · by_cases r0 : r=w 0 <;> by_cases r1 : r=w 1 <;>
          simp [middle,checked,incomingScanStore,incomingBodyRoles,ready,orderedIncomingStore,
            r19,r17,r0,r1,canonical.1,canonical.2]
  rw [final] at firstClear
  have previousBound : result.previous.length≤(store (w 0)).length:=by
    have raw:=scanIncoming_previous_le bound.bits (listCount (store (w 0))) (unframeSuffix (store (w 0))) [] true
      (accepted && listHeaderAccepted (store (w 0)))
    have suffixBound:=unframe_suffix_length (store (w 0))
    simpa only [result,incomingPrefixResult,List.length_nil,Nat.zero_max,Bool.true_and] using raw.trans suffixBound
  have checkedBound : checkTime≤2500*((store (w 0)).length+bound.size+1)^3:=by
    simpa [ready,ne 0 19 (by decide),ne 17 19 (by decide),ne 18 19 (by decide),empty,boundEq,
      Encoding.bits_length] using checkBound
  have linear:=Nat.le_self_pow (by decide : 3≠0) ((store (w 0)).length+bound.size+1)
  refine ⟨1+1+(checkTime+1+((result.previous.length+1)+1+([result.first].length+1))),?_,
    initialized.sequence (checkRun.sequence (previousClear.sequence firstClear))⟩
  simp only [List.length_cons,List.length_nil]
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def redLoopStore (store : Store 30) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current targetLevel : Nat) (edges : List (Nat×Nat))
    (suffix : List Bool) : Store 30:=
  Function.update (Function.update (Function.update store 30 []) 28 suffix) 1
    ((accepted && edges.all (fun edge=>redCondition values current targetLevel edge.1))::tail)
theorem redLoop_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 32,r∈({18,19,20,22,25,26,31}:Finset (Fin 32)) → store r=[])
    (values : List Executable.Node) (current targetLevel : Nat) (inside : current<values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (level : store 21=targetLevel.bits) (budget : (store 29).length=current)
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (input : store 28=Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix)
    (bits : List Bool) (counter : store 30=bits) (length : bits.length=edges.length)
    (limit : Nat) (inputBound : (store 28).length≤limit) :
    ∃ time ≤ edges.length*(20100*((store 17).length+limit+targetLevel.size+1)^4+2)+1,
      Executes (forEach 30 redItem) store time (redLoopStore store accepted tail values current targetLevel edges suffix) := by
  induction edges generalizing store accepted bits with
  | nil=>
    have bitsEmpty : bits=[]:=List.length_eq_zero_iff.mp length
    have counterEmpty : store 30=[]:=counter.trans bitsEmpty
    obtain ⟨ran,halted⟩:=repeat_empty (30:Fin 32) redItem store counterEmpty
    have same : redLoopStore store accepted tail values current targetLevel [] suffix=store := by
      have inputEq : store 28=suffix:=by simpa [Encoding.sequence] using input
      simp only [redLoopStore,List.all_nil,Bool.and_true,←counterEmpty,←inputEq,←status,
        Function.update_eq_self]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,same.symm⟩
  | cons edge edges ih=>
    cases bits with
    | nil=>simp at length
    | cons bit bits=>
      let consumed:=Function.update store 30 bits
      have consumedWork (r : Fin 32) (small : r.val<17) (ne : r≠1) : consumed r=[] := by
        have n30 : r≠30:=by intro eq;subst r;norm_num at small
        simp [consumed,n30,work r small ne]
      have consumedExtra (r : Fin 32) (member : r∈({18,19,20,22,25,26,31}:Finset (Fin 32))) : consumed r=[] := by
        have n30 : r≠30:=by intro eq;subst r;exact (by decide : (30:Fin 32)∉({18,19,20,22,25,26,31}:Finset (Fin 32))) member
        simp [consumed,n30,extraWork r member]
      have inputEq : consumed 28=(Encoding.product Encoding.natural Encoding.natural).encode edge++
          (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix) := by
        simpa [consumed,Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=redItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork consumedExtra values current targetLevel inside sourceSuffix
        (by simp [consumed,source]) (by simp [consumed,level]) (by simp [consumed,budget]) edge
        (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix) inputEq
      let nextAccepted:=accepted && redCondition values current targetLevel edge.1
      let middle:=redItemStore consumed accepted tail values current targetLevel edge
        (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix)
      have middleWork (r : Fin 32) (small : r.val<17) (ne : r≠1) : middle r=[] := by
        have n28 : r≠28:=by intro eq;subst r;norm_num at small
        simp [middle,redItemStore,ne,n28,consumedWork r small ne]
      have middleExtra (r : Fin 32) (member : r∈({18,19,20,22,25,26,31}:Finset (Fin 32))) : middle r=[] := by
        have n1 : r≠1:=by intro eq;subst r;exact (by decide : (1:Fin 32)∉({18,19,20,22,25,26,31}:Finset (Fin 32))) member
        have n28 : r≠28:=by intro eq;subst r;exact (by decide : (28:Fin 32)∉({18,19,20,22,25,26,31}:Finset (Fin 32))) member
        simp [middle,redItemStore,n1,n28,consumedExtra r member]
      have sourceSame : middle 17=store 17:=by simp [middle,redItemStore,consumed]
      have nextSource : middle 17=Encoding.sequence Encoding.node values++sourceSuffix:=sourceSame.trans source
      have nextStatus : middle 1=nextAccepted::tail:=by simp [middle,redItemStore,nextAccepted]
      have nextLevel : middle 21=targetLevel.bits:=by simp [middle,redItemStore,consumed,level]
      have nextBudget : (middle 29).length=current:=by simp [middle,redItemStore,consumed,budget]
      have nextInput : middle 28=Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix:=by
        simp [middle,redItemStore]
      have nextCounter : middle 30=bits:=by simp [middle,redItemStore,consumed]
      have nextLength : bits.length=edges.length:=by simpa using length
      have nextBound : (middle 28).length≤limit := by
        rw [nextInput]
        rw [input,Encoding.sequence,List.length_append,List.length_append] at inputBound
        simp only [List.length_append]
        omega
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted nextStatus
        middleWork middleExtra nextSource nextLevel nextBudget nextInput bits nextCounter nextLength nextBound
      have firstRun:=repeat_iteration (30:Fin 32) redItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have result : redLoopStore middle nextAccepted tail values current targetLevel edges suffix=
          redLoopStore store accepted tail values current targetLevel (edge::edges) suffix := by
        funext r
        by_cases r1 : r=1
        · subst r;simp [redLoopStore,nextAccepted,Bool.and_assoc]
        · by_cases r28 : r=28
          · subst r;simp [redLoopStore]
          · by_cases r30 : r=30
            · subst r;simp [redLoopStore]
            · simp [redLoopStore,middle,redItemStore,consumed,r1,r28,r30]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans result⟩
      · have bodyLimit : bodyTime≤20100*((store 17).length+limit+targetLevel.size+1)^4 := by
          apply bodyBound.trans
          simp only [consumed]
          simp
          gcongr
        rw [sourceSame] at tailBound
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
def redPrefixHeaderRoles : FullListWorkspace 15:=
  ⟨![28,1,0,2,30,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def redIncomingPrefix : Routine 30:=
  sequence (readListHeader 15 redPrefixHeaderRoles) (forEach 30 redItem)
def redPrefixStore (store : Store 30) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current targetLevel : Nat) (edges : List (Nat×Nat))
    (suffix : List Bool) : Store 30:=
  Function.update (Function.update store 28 suffix) 1
    ((accepted && edges.all (fun edge=>redCondition values current targetLevel edge.1))::tail)
theorem redIncomingPrefix_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 32,r∈({18,19,20,22,25,26,31}:Finset (Fin 32)) → store r=[])
    (counterEmpty : store 30=[])
    (values : List Executable.Node) (current targetLevel : Nat) (inside : current<values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (level : store 21=targetLevel.bits) (budget : (store 29).length=current)
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (input : store 28=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++suffix) :
    ∃ time ≤ 23000*((store 17).length+(store 28).length+targetLevel.size+1)^5,
      Executes redIncomingPrefix store time (redPrefixStore store accepted tail values current targetLevel edges suffix) := by
  let codec:=Encoding.product Encoding.natural Encoding.natural
  have positive (edge : Nat×Nat) : 0<(codec.encode edge).length := by
    simp [codec,Encoding.product,Encoding.natural_length]
  have headerWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (redPrefixHeaderRoles i)=[] := by
    fin_cases i <;> simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [redPrefixHeaderRoles,work,counterEmpty]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 15 redPrefixHeaderRoles store accepted tail
    status headerWork codec positive edges suffix input
  let middle:=Function.update (Function.update store 28 (Encoding.sequence codec edges++suffix))
    30 (List.replicate edges.length true)
  have middleStatus : middle 1=accepted::tail:=by simp [middle,status]
  have middleWork (r : Fin 32) (small : r.val<17) (ne : r≠1) : middle r=[] := by
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    have n30 : r≠30:=by intro eq;subst r;norm_num at small
    simp [middle,n28,n30,work r small ne]
  have middleExtra (r : Fin 32) (member : r∈({18,19,20,22,25,26,31}:Finset (Fin 32))) : middle r=[] := by
    have n28 : r≠28:=by intro eq;subst r;exact (by decide : (28:Fin 32)∉({18,19,20,22,25,26,31}:Finset (Fin 32))) member
    have n30 : r≠30:=by intro eq;subst r;exact (by decide : (30:Fin 32)∉({18,19,20,22,25,26,31}:Finset (Fin 32))) member
    simp [middle,n28,n30,extraWork r member]
  have inputLength : (middle 28).length≤(store 28).length := by
    rw [input]
    change (Encoding.sequence codec edges++suffix).length≤
      ((Encoding.natural.encode edges.length++Encoding.sequence codec edges)++suffix).length
    simp only [List.length_append]
    omega
  obtain ⟨loopTime,loopBound,loopRun⟩:=redLoop_executes middle accepted tail middleStatus middleWork middleExtra
    values current targetLevel inside sourceSuffix (by simp [middle,source]) (by simp [middle,level])
    (by simp [middle,budget]) edges suffix (by simp [middle,codec])
    (List.replicate edges.length true) (by simp [middle]) (by simp) (store 28).length inputLength
  have sourceSame : middle 17=store 17:=by simp [middle]
  rw [sourceSame] at loopBound
  have restored : redLoopStore middle accepted tail values current targetLevel edges suffix=
      redPrefixStore store accepted tail values current targetLevel edges suffix := by
    funext r
    by_cases r1 : r=1
    · subst r;simp [redLoopStore,redPrefixStore]
    · by_cases r28 : r=28
      · subst r;simp [redLoopStore,redPrefixStore]
      · by_cases r30 : r=30
        · subst r;simp [redLoopStore,redPrefixStore,counterEmpty]
        · simp [redLoopStore,redPrefixStore,middle,r1,r28,r30]
  rw [restored] at loopRun
  have countBound : edges.length≤(store 28).length := by
    have count:=VerifiedParser.sequence_count_le positive edges
    rw [input]
    change edges.length≤((Encoding.natural.encode edges.length++Encoding.sequence codec edges)++suffix).length
    simp only [List.length_append]
    omega
  change headerTime≤1820*((store 28).length+1)^3 at headerBound
  let S:=(store 17).length+(store 28).length+targetLevel.size+1
  have positiveS : 1≤S:=by dsimp [S];omega
  have countS : edges.length≤S:=by dsimp [S];omega
  have headerLimit : headerTime≤1820*S^3 := by
    apply headerBound.trans
    gcongr
    dsimp [S]
    omega
  have loopLimit : loopTime≤20100*S^5+2*S+1 := by
    have bound : loopTime≤S*(20100*S^4+2)+1:=loopBound.trans (by gcongr)
    nlinarith [show S*S^4=S^5 by ring]
  have cube : S^3≤S^5:=Nat.pow_le_pow_right positiveS (by decide)
  have single : S≤S^5:=Nat.le_self_pow (by decide) _
  refine ⟨headerTime+1+loopTime,?_,headerRun.sequence loopRun⟩
  change headerTime+1+loopTime≤23000*S^5
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def fullIncomingOrderRoles : FullIncomingWorkspace 15:=
  ⟨![28,1,0,2,30,3,8,9,4,10,11,5,6,7,12,13,14,33,24,34],by decide⟩
def fullIncomingRedRoles : Fin 32 ↪ Fin 35 where
  toFun r:=⟨r.val,by have:=r.isLt;omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 35=>r.val) equal
def fullIncomingPrefix : Routine 33:=
  sequence (ofProgram (ListPrograms.copyProgram 32 28 32 4))
    (sequence (orderedIncomingPrefix 15 fullIncomingOrderRoles)
      (sequence (clear 28)
        (sequence (move 32 32 28 4) (mapRegisters fullIncomingRedRoles redIncomingPrefix))))
def incomingCondition (values : List Executable.Node) (current targetLevel : Nat)
    (edges : List (Nat×Nat)) : Bool:=
  incomingCheck current none edges && edges.all (fun edge=>redCondition values current targetLevel edge.1)
def fullIncomingStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current targetLevel : Nat) (edges : List (Nat×Nat))
    (suffix : List Bool) : Store 33:=
  Function.update (Function.update store 28 suffix) 1
    ((accepted && incomingCondition values current targetLevel edges)::tail)
theorem fullIncomingPrefix_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,22,25,26,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (current targetLevel : Nat) (inside : current<values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (level : store 21=targetLevel.bits) (currentBits : store 24=current.bits) (budget : (store 29).length=current)
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (input : store 28=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++suffix) :
    ∃ time ≤ 26000*((store 17).length+(store 28).length+targetLevel.size+current.size+1)^5,
      Executes fullIncomingPrefix store time (fullIncomingStore store accepted tail values current targetLevel edges suffix) := by
  have copied:=copy_executes 32 28 32 4 (by decide) (by decide) (by decide) store
    (work 4 (by decide) (by decide))
  rw [extraWork 32 (by decide),List.append_nil] at copied
  let ready:=Function.update store 32 (store 28)
  have orderWork (i : Fin 20) (lower : 2≤ i.val) (upper : i.val≤17) : ready (fullIncomingOrderRoles i)=[]:=by
    fin_cases i
    all_goals try (norm_num at lower)
    all_goals try (norm_num at upper)
    all_goals simp [ready,fullIncomingOrderRoles,work,extraWork]
  obtain ⟨orderTime,orderBound,ordered⟩:=orderedIncomingPrefix_executes 15 fullIncomingOrderRoles ready accepted tail
    (by simp [ready,fullIncomingOrderRoles,status]) orderWork
    (by simp [ready,fullIncomingOrderRoles,extraWork]) current
    (by simp [ready,fullIncomingOrderRoles,currentBits]) edges suffix
    (by simp [ready,fullIncomingOrderRoles,input])
  let orderedFlag:=accepted && incomingCheck current none edges
  let checked:=orderedIncomingStore 15 fullIncomingOrderRoles ready accepted tail current edges suffix
  have checkedSource : checked 28=suffix:=by simp [checked,orderedIncomingStore,fullIncomingOrderRoles]
  have cleared:=clear_executes (28:Fin 35) checked
  rw [checkedSource] at cleared
  let middle:=Function.update checked 28 []
  have moved:=move_executes 32 32 28 4 (by decide) (by decide) (by decide) middle
    (by simp [middle,checked,orderedIncomingStore,fullIncomingOrderRoles,ready,work])
  have backup : middle 32=store 28:=by simp [middle,checked,orderedIncomingStore,fullIncomingOrderRoles,ready]
  have destination : middle 28=[]:=by simp [middle]
  rw [backup,destination,List.append_nil] at moved
  let restored:=Function.update (Function.update middle 28 (store 28)) 32 []
  have restored_eq : restored=Function.update store 1 (orderedFlag::tail):=by
    funext r
    by_cases r1 : r=1
    · subst r;simp [restored,middle,checked,orderedIncomingStore,fullIncomingOrderRoles,orderedFlag]
    · by_cases r28 : r=28
      · subst r;simp [restored,r1]
      · by_cases r32 : r=32
        · subst r;simp [restored,extraWork]
        · simp [restored,middle,checked,orderedIncomingStore,fullIncomingOrderRoles,ready,r1,r28,r32]
  let localStore : Store 30:=restored ∘ fullIncomingRedRoles
  have localWork (r : Fin 32) (small : r.val<17) (ne : r≠1) : localStore r=[]:=by
    have movedNe : fullIncomingRedRoles r≠1:=by
      intro eq;apply ne;apply Fin.ext;exact congrArg (fun r:Fin 35=>r.val) eq
    simp [localStore,restored_eq,movedNe,work _ small movedNe]
  have localExtra (r : Fin 32) (member : r∈({18,19,20,22,25,26,31}:Finset (Fin 32))) : localStore r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [localStore,restored_eq,fullIncomingRedRoles,extraWork]
  obtain ⟨redTime,redBound,redRun⟩:=redIncomingPrefix_executes localStore orderedFlag tail
    (by simp [localStore,restored_eq,fullIncomingRedRoles]) localWork localExtra
    (by simp [localStore,restored_eq,fullIncomingRedRoles,extraWork]) values current targetLevel inside sourceSuffix
    (by simp [localStore,restored_eq,fullIncomingRedRoles,source])
    (by simp [localStore,restored_eq,fullIncomingRedRoles,level])
    (by simp [localStore,restored_eq,fullIncomingRedRoles,budget]) edges suffix
    (by simp [localStore,restored_eq,fullIncomingRedRoles,input])
  have relocated : Executes (mapRegisters fullIncomingRedRoles redIncomingPrefix) restored redTime
      (fullIncomingStore store accepted tail values current targetLevel edges suffix):=by
    apply relocate_executes_frame redIncomingPrefix fullIncomingRedRoles restored
      (fullIncomingStore store accepted tail values current targetLevel edges suffix) localStore
      (redPrefixStore localStore orderedFlag tail values current targetLevel edges suffix) redTime rfl _ _ redRun
    · intro r
      fin_cases r <;> simp [fullIncomingStore,redPrefixStore,localStore,restored_eq,fullIncomingRedRoles,
        orderedFlag,incomingCondition,Bool.and_assoc]
    · intro r outside
      have n1 : r≠1:=by intro eq;subst r;exact outside 1 rfl
      have n28 : r≠28:=by intro eq;subst r;exact outside 28 rfl
      simp [fullIncomingStore,restored_eq,n1,n28]
  have sourceLength : localStore 17=store 17:=by simp [localStore,restored_eq,fullIncomingRedRoles]
  have inputLength : localStore 28=store 28:=by simp [localStore,restored_eq,fullIncomingRedRoles]
  rw [sourceLength,inputLength] at redBound
  change orderTime≤2520*((ready 28).length+current.size+1)^3 at orderBound
  have readyInput : ready 28=store 28:=by simp [ready]
  rw [readyInput] at orderBound
  have suffixBound : suffix.length≤(store 28).length:=by rw [input,List.length_append];omega
  let S:=(store 17).length+(store 28).length+targetLevel.size+current.size+1
  have positiveS : 1≤S:=by dsimp [S];omega
  have orderLimit : orderTime≤2520*S^3:=by apply orderBound.trans;gcongr;dsimp [S];omega
  have redLimit : redTime≤23000*S^5:=by apply redBound.trans;gcongr;dsimp [S];omega
  have cube : S^3≤S^5:=Nat.pow_le_pow_right positiveS (by decide)
  have linear : S≤S^5:=Nat.le_self_pow (by decide) _
  have inputLimit : (store 28).length≤S:=by dsimp [S];omega
  refine ⟨_,?_,copied.sequence (ordered.sequence (cleared.sequence (moved.sequence relocated)))⟩
  change (5*(store 28).length+2)+1+(orderTime+1+(suffix.length+1+1+(6*(store 28).length+4+1+redTime)))≤26000*S^5
  omega
theorem incomingCondition_vista (vista : Executable.Vista) (current : Nat) :
    incomingCondition vista.nodes.toList current (vista.node current).level (vista.node current).incoming=
      (Executable.countsSorted (vista.node current).incoming &&
        (vista.node current).incoming.all (fun edge=>edge.1<current &&
          (vista.node edge.1).level+1==(vista.node current).level)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [incomingCondition,Bool.and_eq_true,incomingCheck_iff,List.all_eq_true]
  simp only [redCondition_vista,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,fun edge member=>(h.2 edge member).1⟩,h.2⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def initialNodeRoles : Fin 8 ↪ Fin 35:=⟨![21,22,28,1,0,2,3,4],by decide⟩
def initialNodeRoutine : Routine 33:=
  sequence (mapRegisters initialNodeRoles initialCheckRoutine) (sequence (clear 22) (clear 28))
def initialNodeCondition (node : Executable.Node) : Bool:=
  decide (node.level=0) && node.parent.isNone && decide (node.degree=0) && decide (node.incoming=[])
def initialNodeStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (node : Executable.Node) : Store 33:=
  Function.update (Function.update (Function.update store 22 []) 28 []) 1
    ((accepted && initialNodeCondition node)::tail)
theorem initialNode_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (node : Executable.Node) (level : store 21=node.level.bits)
    (reference : store 22=(parentCode node).bits) (input : store 28=nodeSuffix node) :
    ∃ time ≤ 400*((Encoding.node.encode node).length+1),
      Executes initialNodeRoutine store time (initialNodeStore store accepted tail node) := by
  let localStore : Store 6:=store ∘ initialNodeRoles
  have localWork (r : Fin 8) (large : 4≤r.val) : localStore r=[]:=by
    fin_cases r
    all_goals try (norm_num at large)
    all_goals simp [localStore,initialNodeRoles,work]
  have checked:=initialCheck_executes localStore accepted tail
    (by simp [localStore,initialNodeRoles,status]) localWork
  have condition : initialCheck localStore=initialNodeCondition node:=by
    apply Bool.eq_iff_iff.mpr
    have zero (n : Nat) : n.bits=[] ↔ n=0:=by
      change n.bits=Nat.bits 0 ↔ n=0
      exact Encoding.bits_injective.eq_iff
    change ((decide (store 21=[]) && decide (store 22=[]) && decide (store 28=[false,false]))=true) ↔ _
    rw [level,reference,input]
    simp only [Bool.and_eq_true,decide_eq_true_eq,zero,parentCode_zero_iff,nodeSuffix_empty_iff,
      initialNodeCondition,Option.isNone_iff_eq_none]
    tauto
  rw [condition] at checked
  let flag:=accepted && initialNodeCondition node
  let checkedStore:=Function.update store 1 (flag::tail)
  have relocated : Executes (mapRegisters initialNodeRoles initialCheckRoutine) store (initialCost localStore) checkedStore:=by
    apply relocate_executes_frame initialCheckRoutine initialNodeRoles store checkedStore localStore
      (Function.update localStore 3 (flag::tail)) (initialCost localStore) rfl _ _ checked
    · intro r;fin_cases r <;> simp [checkedStore,localStore,initialNodeRoles]
    · intro r outside
      have n1 : r≠1:=by intro eq;subst r;exact outside 3 rfl
      simp [checkedStore,n1]
  have clearParent:=clear_executes (22:Fin 35) checkedStore
  have parentValue : checkedStore 22=(parentCode node).bits:=by simp [checkedStore,reference]
  rw [parentValue,Encoding.bits_length] at clearParent
  let middle:=Function.update checkedStore 22 []
  have clearInput:=clear_executes (28:Fin 35) middle
  have suffixValue : middle 28=nodeSuffix node:=by simp [middle,checkedStore,input]
  rw [suffixValue] at clearInput
  have final : Function.update middle 28 []=initialNodeStore store accepted tail node:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r22 : r=22 <;> by_cases r28 : r=28 <;>
      simp [middle,checkedStore,initialNodeStore,r1,r22,r28,flag]
  rw [final] at clearInput
  have size:=node_metadata_size_le node
  have suffixSize:=nodeSuffix_length_le node
  have firstCost:=initialCost_le localStore
  change initialCost localStore≤100*((store 21).length+(store 22).length+(store 28).length+1) at firstCost
  rw [level,reference,input,Encoding.bits_length,Encoding.bits_length] at firstCost
  exact ⟨initialCost localStore+1+((parentCode node).size+1+1+((nodeSuffix node).length+1)),by omega,
    relocated.sequence (clearParent.sequence clearInput)⟩
theorem initialNodeCondition_vista (vista : Executable.Vista) (current : Nat)
    (initial : (vista.node current).level=0) :
    initialNodeCondition (vista.node current)=Executable.nodeValid vista current:=by
  apply Bool.eq_iff_iff.mpr
  simp [initialNodeCondition,Executable.nodeValid,initial,List.isEmpty_iff]
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def parentReferenceClean : Routine 26:=sequence binaryParentCheck (clearRegisters redCleanupRegisters)
def parentCleanStore (store : Store 26) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current : Nat) (node : Executable.Node) : Store 26:=
  Function.update (Function.update (Function.update store 22 []) 25 []) 1
    ((accepted && parentCheck values current node)::tail)
theorem parentReferenceClean_executes (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 28,r∈({18,19,20,26}:Finset (Fin 28)) → store r=[])
    (values : List Executable.Node) (current : Nat) (node : Executable.Node)
    (inside : current<values.length) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (level : store 21=node.level.bits) (reference : store 22=(parentCode node).bits)
    (leader : store 23=[node.leader]) (currentIndex : store 24=current.bits)
    (budget : (store 25).length=current) :
    ∃ time ≤ 10020*((store 17).length+(Encoding.node.encode node).length+1)^4,
      Executes parentReferenceClean store time (parentCleanStore store accepted tail values current node) := by
  obtain ⟨time,bounded,executed⟩:=binaryParentCheck_polynomial store accepted tail status work extraWork
    values current node inside suffix source level reference leader currentIndex budget
  let result:=binaryParentStore store accepted tail values current node inside
  let selected:=selectedParent values current node inside
  have count:=node_sequence_count_le values
  have indexBound : current≤(store 17).length:=by rw [source,List.length_append];omega
  have selectedLength : (Encoding.node.encode values[selected]).length≤(store 17).length:=by
    have member:=node_sequence_member_le values values[selected] (List.getElem_mem selected.isLt)
    rw [source,List.length_append]
    omega
  have metadata:=node_metadata_size_le values[selected]
  have currentMetadata:=node_metadata_size_le node
  have rest:=nodeSuffix_length_le values[selected]
  have registerBound (r : Fin 28) (member : r∈redCleanupRegisters) :
      (result r).length≤(store 17).length+(Encoding.node.encode node).length+1:=by
    simp only [redCleanupRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · change values[selected].level.bits.length≤_
      rw [Encoding.bits_length]
      omega
    · change (parentCode values[selected]).bits.length≤_
      rw [Encoding.bits_length]
      omega
    · change 1≤_
      omega
    · change (List.replicate (min (parentCode node) (store 25).length-1) true).length≤_
      rw [List.length_replicate,budget]
      omega
    · change (nodeSuffix values[selected]).length≤_
      omega
    · change (store 22).length≤_
      rw [reference,Encoding.bits_length]
      omega
  obtain ⟨cleanupTime,cleanupBound,cleanupRun⟩:=clear_selected_executes redCleanupRegisters result
    ((store 17).length+(Encoding.node.encode node).length+1) registerBound
  have restored : clearedStore redCleanupRegisters result=parentCleanStore store accepted tail values current node:=by
    funext r
    fin_cases r <;> simp [clearedStore,redCleanupRegisters,result,binaryParentStore,parentCleanStore,
      lookupStore,prepareParentStore,work,extraWork]
  rw [restored] at cleanupRun
  have growth:=Nat.le_self_pow (by decide : 4≠0)
    ((store 17).length+(Encoding.node.encode node).length+1)
  change cleanupTime≤6*((store 17).length+(Encoding.node.encode node).length+1+2) at cleanupBound
  exact ⟨time+1+cleanupTime,by omega,executed.sequence cleanupRun⟩
end Counting.StackMachine.DagValidation
end


