-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_host_input_timeline
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:22:34.387824+00:00
-- url     : https://prove2.me/submissions/119dd51c-d378-4ac0-8c7e-60ee9f134182

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

open DynBrooks DynApproxIdx.Main.NativeFIFO

set_option linter.unusedSimpArgs false

private theorem feedsAppend {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (start : Option (BankConfig w))
    (xs ys : List (List ℕ)) :
    bankStateFrom L ω start (xs++ys)=bankStateFrom L ω (bankStateFrom L ω start xs) ys := by
  induction xs generalizing start with
  | nil=>cases start <;>rfl
  | cons x xs ih=>cases start with
    | none=>cases ys <;>rfl
    | some c=>exact ih (bankComplete L ω (bankFeed c x))

private theorem finishedPrefix {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (hi : i ≤ ops.length) : (bankStart L ω inp ops i).bind (bankComplete L ω)=
      bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) := by
  cases i with
  | zero=>cases h:bankComplete L ω (bankInit w inp) <;>simp [bankStart,h,bankStateFrom]
  | succ i=>
    have inRange:i<ops.length:=by omega
    rw [List.take_succ_eq_append_getElem inRange,feedsAppend]
    simp only [bankStart,List.getElem?_eq_getElem inRange]
    cases h:bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) with
    | none=>rfl
    | some c=>cases h':bankComplete L ω (bankFeed c ops[i]) <;>simp [bankStateFrom,h']

private theorem incrementStart {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (hi:i<ops.length) : bankStart L ω inp ops (i+1)=
    ((bankStart L ω inp ops i).bind (bankComplete L ω)).map (fun d=>bankFeed d ops[i]) := by
  rw [finishedPrefix L ω inp ops i hi.le]
  simp only [bankStart,List.getElem?_eq_getElem hi]
  cases bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) <;>rfl

private theorem firstComplete {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c d : BankConfig w) :
    bankComplete L ω c=some d ↔ ∃ n, d=bankRun L ω c n ∧ BankCompleted L d ∧ ∀ i<n,¬BankCompleted L (bankRun L ω c i) := by
  classical
  by_cases existsN:∃n,BankCompleted L (bankRun L ω c n)
  · rw [bankComplete,dif_pos existsN,Option.some.injEq]
    constructor
    · intro hd;subst d;exact ⟨_,rfl,Nat.find_spec existsN,fun _ h=>Nat.find_min existsN h⟩
    · rintro ⟨n,hd,done,no⟩
      have hn:Nat.find existsN=n:=by
        have a:=Nat.find_min' existsN (hd▸done)
        have b:¬Nat.find existsN<n:=fun h=>no _ h (Nat.find_spec existsN)
        omega
      rw [hn,hd]
  · rw [bankComplete,dif_neg existsN]
    constructor
    · intro h;cases h
    · rintro ⟨n,h,done,_⟩;exact (existsN ⟨n,h▸done⟩).elim

private theorem hostUntil {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops : List (List ℕ)) (last i : ℕ)
    (c : BankConfig w) (n : ℕ) (early : ∀ a<n,¬BankCompleted L (bankRun L ω c a)) :
    (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩ := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun a ha=>early _ (by omega))]
    have openNow:=early n (by omega)
    simp only [hostTick,openNow,if_false]
    change (⟨i,bankStep L ω (bankRun L ω c n)⟩:HostCursor w)=⟨i,_⟩
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]

private theorem hostPrefix {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (last : ℕ)
    (valid:last ≤ ops.length) (t : ℕ) :
    let u:=(hostTick L ops last ω)^[t] (⟨0,bankInit w inp⟩:HostCursor w);
    u.operation ≤ last ∧ ∃ c a,bankStart L ω inp ops u.operation=some c ∧
      u.machine=bankRun L ω c a ∧ ∀ b<a,¬BankCompleted L (bankRun L ω c b) := by
  let init:HostCursor w:=⟨0,bankInit w inp⟩
  let tick:=hostTick L ops last ω
  change (tick^[t] init).operation ≤ last ∧ _
  induction t with
  | zero=>exact ⟨Nat.zero_le _,_,0,rfl,rfl,by omega⟩
  | succ t ih=>
    let u:=tick^[t] init
    obtain ⟨(limit:u.operation≤last),c,a,(start:bankStart L ω inp ops u.operation=some c),(st:u.machine=bankRun L ω c a),early⟩:=ih
    change (tick^[t+1] init).operation ≤ last ∧ ∃ v n,bankStart L ω inp ops (tick^[t+1] init).operation=some v ∧
      (tick^[t+1] init).machine=bankRun L ω v n ∧ _
    rw [Function.iterate_succ_apply']
    change (tick u).operation≤last ∧ ∃ v n,bankStart L ω inp ops (tick u).operation=some v ∧ (tick u).machine=bankRun L ω v n ∧ _
    by_cases closed:BankCompleted L u.machine
    · by_cases more:u.operation<last
      · have idx:u.operation<ops.length:=by omega
        have dest:tick u=⟨u.operation+1,bankFeed u.machine ops[u.operation]⟩:=by simp [tick,hostTick,closed,more,List.getElem?_eq_getElem idx]
        rw [dest]
        refine ⟨by change u.operation+1≤last;omega,_,0,?_,rfl,by omega⟩
        have hclose:= (firstComplete L ω c u.machine).2 ⟨a,st,closed,early⟩
        change bankStart L ω inp ops (u.operation+1)=_
        rw [incrementStart _ _ _ _ _ idx,start,Option.bind_some,hclose];rfl
      · have dest:tick u=u:=by simp [tick,hostTick,closed,more]
        rw [dest];exact ⟨limit,c,a,start,st,early⟩
    · have dest:tick u=⟨u.operation,bankStep L ω u.machine⟩:=by simp [tick,hostTick,closed]
      rw [dest]
      refine ⟨limit,c,a+1,start,?_,?_⟩
      · change bankStep L ω u.machine=(bankStep L ω)^[a+1] c;rw [Function.iterate_succ_apply',st];rfl
      · intro b hb
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with small|eq
        · exact early _ small
        · subst b;rw [←st];exact closed

private theorem startOccurs {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (last : ℕ)
    (valid:last ≤ ops.length) (i : ℕ) (hi:i ≤ last) (c : BankConfig w) (hs:bankStart L ω inp ops i=some c) :
    ∃ t,(hostTick L ops last ω)^[t] (⟨0,bankInit w inp⟩:HostCursor w)=⟨i,c⟩ := by
  let init:HostCursor w:=⟨0,bankInit w inp⟩
  let tick:=hostTick L ops last ω
  induction i generalizing c with
  | zero=>have same:bankInit w inp=c:=Option.some.inj hs;subst c;exact ⟨0,rfl⟩
  | succ i ih=>
    have idx:i<ops.length:=by omega
    rw [incrementStart _ _ _ _ _ idx] at hs
    cases h0:bankStart L ω inp ops i with
    | none=>simp [h0] at hs
    | some prev=>
      cases h1:bankComplete L ω prev with
      | none=>simp [h0,h1] at hs
      | some done=>
        simp only [h0,Option.bind_some,h1,Option.map_some,Option.some.injEq] at hs
        subst c
        obtain ⟨t,(atStart:tick^[t] init=⟨i,prev⟩)⟩:=ih (by omega) prev h0
        obtain ⟨n,atEnd,closed,early⟩:=(firstComplete _ _ _ _).1 h1
        have join:tick^[n+t] init=⟨i,done⟩:=by rw [Function.iterate_add_apply,atStart];exact (hostUntil L ω ops last i prev n early).trans (congrArg (fun x=>(⟨i,x⟩:HostCursor w)) atEnd.symm)
        refine ⟨n+t+1,?_⟩
        change tick^[n+t+1] init=_
        rw [Function.iterate_succ_apply',join]
        have more:i<last:=by omega
        simp [tick,hostTick,closed,more,List.getElem?_eq_getElem idx]

private theorem timelineBase {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) (last : ℕ) (valid : last ≤ ops.length) :
    let source : HostCursor w:=⟨0,bankInit w inp⟩;let tick:=hostTick L ops last ω;let host:=fun t=>tick^[t] source;
    (∀ t, let u:=host t; u.operation ≤ last ∧ ∃ c a,bankStart L ω inp ops u.operation=some c ∧
      u.machine=bankRun L ω c a ∧ ∀ b<a,¬BankCompleted L (bankRun L ω c b)) ∧
    (∀ i ≤ last,∀ c, bankStart L ω inp ops i=some c → ∃ t,host t=⟨i,c⟩) ∧
    (∀ out, bankOutput L ω inp ops last=some out ↔ ∃ a b c d,a ≤ b ∧ bankStart L ω inp ops last=some c ∧
      host a=⟨last,c⟩ ∧ BankCompleted L d ∧ (∀ r,host (b+r)=⟨last,d⟩) ∧
      out=d.cpu.output.drop c.cpu.output.length) := by
  dsimp only
  let init:HostCursor w:=⟨0,bankInit w inp⟩
  let tick:=hostTick L ops last ω
  refine ⟨hostPrefix L ω inp ops last valid,startOccurs L ω inp ops last valid,?_⟩
  intro out
  constructor
  · intro hout
    cases hs:bankStart L ω inp ops last with
    | none=>simp [bankOutput,hs] at hout
    | some c=>
      cases hd:bankComplete L ω c with
      | none=>simp [bankOutput,hs,hd] at hout
      | some d=>
        have value:d.cpu.output.drop c.cpu.output.length=out:=by simpa [bankOutput,hs,hd] using hout
        obtain ⟨n,atEnd,closed,early⟩:=(firstComplete _ _ _ _).1 hd
        obtain ⟨a,(atStart:tick^[a] init=⟨last,c⟩)⟩:=startOccurs L ω inp ops last valid last le_rfl c hs
        have join:tick^[n+a] init=⟨last,d⟩:=by rw [Function.iterate_add_apply,atStart];exact (hostUntil L ω ops last last c n early).trans (congrArg (fun x=>(⟨last,x⟩:HostCursor w)) atEnd.symm)
        refine ⟨a,n+a,c,d,by omega,rfl,atStart,closed,?_,value.symm⟩
        intro r
        change tick^[n+a+r] init=⟨last,d⟩
        induction r with
        | zero=>exact join
        | succ r ih=>rw [show n+a+(r+1)=(n+a+r)+1 by omega,Function.iterate_succ_apply',ih];simp [tick,hostTick,closed]
  · rintro ⟨a,b,c,d,_,hs,_,closed,stay,value⟩
    have atEnd:tick^[b] init=⟨last,d⟩:=by simpa using stay 0
    have H:=hostPrefix L ω inp ops last valid b
    change (tick^[b] init).operation≤last ∧ ∃ v n,bankStart L ω inp ops (tick^[b] init).operation=some v ∧ (tick^[b] init).machine=bankRun L ω v n ∧ _ at H
    rw [atEnd] at H
    obtain ⟨_,v,n,(hv:bankStart L ω inp ops last=some v),(dstate:d=bankRun L ω v n),early⟩:=H
    rw [hs] at hv;cases hv
    have stop:bankComplete L ω c=some d:=(firstComplete _ _ _ _).2 ⟨n,dstate,closed,early⟩
    simp [bankOutput,hs,stop,value]

private theorem wordPrefix {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) (n : ℕ) :
    lanePrefix ask s (List.ofFn fun i : Fin n => ω i) = chronologicalLanes ask s ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    change ((List.ofFn fun i : Fin n => ω i) ++ [ω n]).foldl (laneSupply ask) (.initial s) = _
    rw [List.foldl_append]
    change laneSupply ask (lanePrefix ask s (List.ofFn fun i : Fin n => ω i)) (ω n) = _
    rw [ih]
    rfl

private theorem requestAt {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω : ℕ → BitVec w) (n : ℕ) :
    demandAt (pairedLaneDemand ask s) ω n =
      (ask (chronologicalLanes ask s ω n).state).map fun q => (chronologicalLanes ask s ω n).key q := by
  simp only [demandAt, pairedLaneDemand, wordPrefix]

private theorem matchCall {S : Type} {w : ℕ} (ask : LaneOracle S w) (s : S)
    (ω v : ℕ → BitVec w) (h : DemandMatches (pairedLaneDemand ask s) ω v) (r : ℕ) :
    chronologicalLanes ask s ω r = virtualLanes ask s v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [chronologicalLanes, virtualLanes, ← ih]
    cases hq : ask (chronologicalLanes ask s ω r).state with
    | none => simp [laneSupply, hq]
    | some q =>
      have hw := h r ((chronologicalLanes ask s ω r).key q) (by simp [requestAt, hq])
      simp [laneSupply, hq, hw]

private theorem silentPos {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (ω : ℕ→BitVec w) (s : HostCursor w) (hc : coinHere L s=false) :
    (hostTick L ops last ω s).machine.cpu.coinPos=s.machine.cpu.coinPos := by
  classical
  by_cases blocked:BankCompleted L s.machine
  · simp only [hostTick,blocked,if_true]
    split <;> try rfl
    split <;> rfl
  · simp only [hostTick,blocked,if_false]
    cases h:L[s.machine.cpu.pc]? with
    | none => simp [bankStep,h]
    | some i =>
      cases i with
      | core cmd =>
        cases cmd with
        | coin x => simp [coinHere,h] at hc
        | read x => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode]; split <;> rfl
        | bltz i target => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode]; split <;> rfl
        | _ => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode,Config.assign]
      | _ => simp [bankStep,h,Config.assign]

private theorem coinIncrements {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (ω : ℕ→BitVec w) (s : HostCursor w) (hc : coinHere L s=true) :
    (hostTick L ops last ω s).machine.cpu.coinPos=s.machine.cpu.coinPos+1 := by
  obtain ⟨i,atCoin⟩ : ∃ i,L[s.machine.cpu.pc]?=some (.core (.coin i)) := by
    cases h:L[s.machine.cpu.pc]? with
    | none => simp [coinHere,h] at hc
    | some instr =>
      cases instr with
      | core op =>
        cases op <;> try simp [coinHere,h] at hc
        exact ⟨_,rfl⟩
      | _ => simp [coinHere,h] at hc
  have working : ¬BankCompleted L s.machine := by
    rintro ⟨⟨j,hj⟩,_⟩
    rw [atCoin] at hj
    cases hj
  simp [hostTick,working,bankStep,atCoin,step,List.getElem?_map,BankInstr.coreOpcode]

private def history {α : Type} (f : α→α) (coin : α→Bool) (tag : α→ℕ) (s : α) (t : ℕ) : List ℕ :=
  ((List.range t).filter fun i=>coin (f^[i] s)).map fun i=>tag (f^[i] s)

private theorem history_succ {α : Type} (f : α→α) (coin : α→Bool) (tag : α→ℕ) (s : α) (t : ℕ) :
    history f coin tag s (t+1)=history f coin tag s t++(if coin (f^[t] s) then [tag (f^[t] s)] else []) := by
  simp only [history,List.range_succ,List.filter_append,List.map_append]
  cases hc:coin (f^[t] s) <;> simp [hc]

private structure Prefix {w : ℕ} (tick : HostCursor w→HostCursor w) (L : BankProgram)
    (z : LaneCursor (HostCursor w)) (now : HostCursor w) (seen : List ℕ) : Prop where
  cursor : now.machine.cpu.coinPos=seen.length
  counts : ∀ b,z.seen b=seen.count b
  interval : ∃ d,tick^[d] z.state=now ∧ ∀ i<d,coinHere L (tick^[i] z.state)=false

private theorem atCoin (scan : OracleScanSpec) {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) (ω : ℕ→BitVec w) (z : LaneCursor (HostCursor w)) (now : HostCursor w) (seen : List ℕ)
    (p : Prefix (hostTick L ops last ω) L z now seen) (hc : coinHere L now=true) :
    ∃ q,hostOracle L ops last tag z.state=some q ∧ q.lane=tag now.operation now.machine.cpu.pc ∧
       q.resume (ω now.machine.cpu.coinPos)=hostTick L ops last ω now := by
  let f:=hostTick L ops last ω
  obtain ⟨d,(endGap : f^[d] z.state=now),quiet⟩:=p.interval
  have behavior:=scan w L ops last tag z.state ω
  change (match hostOracle L ops last tag z.state with
    | none=>_ | some _=>_) at behavior
  cases hq:hostOracle L ops last tag z.state with
  | none =>
    rw [hq] at behavior
    obtain ⟨silent,_⟩:=behavior d
    change coinHere L (f^[d] z.state)=false at silent
    rw [endGap,hc] at silent
    contradiction
  | some q =>
    rw [hq] at behavior
    obtain ⟨n,before,found,who,cursor,resume⟩:=behavior
    change coinHere L (f^[n] z.state)=true at found
    have same : n=d := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have silent:=quiet n h
        rw [found] at silent
        contradiction
      · have silent:=before d h
        change coinHere L (f^[d] z.state)=false at silent
        rw [endGap,hc] at silent
        contradiction
    subst n
    change q.lane=tag (f^[d] z.state).operation (f^[d] z.state).machine.cpu.pc at who
    change (f^[d] z.state).machine.cpu.coinPos=z.state.machine.cpu.coinPos at cursor
    change f^[d+1] z.state=q.resume (ω z.state.machine.cpu.coinPos) at resume
    rw [Function.iterate_succ_apply',endGap] at resume
    rw [endGap] at who cursor
    exact ⟨q,rfl,who,by rw [cursor];exact resume.symm⟩

private theorem stoppedAt (scan : OracleScanSpec) {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) (ω : ℕ→BitVec w) (s : HostCursor w) (t : ℕ) (z : LaneCursor (HostCursor w)) (seen : List ℕ)
    (p : Prefix (hostTick L ops last ω) L z ((hostTick L ops last ω)^[t] s) seen) :
    hostOracle L ops last tag z.state=none ↔ ∀ (m : ℕ), t ≤ m → coinHere L ((hostTick L ops last ω)^[m] s)=false := by
  let f:=hostTick L ops last ω
  obtain ⟨d,(endGap : f^[d] z.state=f^[t] s),quiet⟩:=p.interval
  have behavior:=scan w L ops last tag z.state ω
  change (match hostOracle L ops last tag z.state with | none=>_ | some _=>_) at behavior
  have ahead (r : ℕ) : f^[r+d] z.state=f^[r+t] s := by rw [Function.iterate_add_apply,Function.iterate_add_apply,endGap]
  constructor
  · intro h m hm
    rw [h] at behavior
    have silent:coinHere L (f^[m-t+d] z.state)=false:=(behavior (m-t+d)).1
    rw [ahead,show m-t+t=m by omega] at silent
    exact silent
  · intro after
    cases hq:hostOracle L ops last tag z.state with
    | none => rfl
    | some q =>
      rw [hq] at behavior
      obtain ⟨n,_,found,_,_,_⟩:=behavior
      change coinHere L (f^[n] z.state)=true at found
      by_cases hn:n<d
      · have bad:=quiet n hn
        rw [found] at bad
        contradiction
      · have silent:=after (n-d+t) (by omega)
        have same := ahead (n-d)
        rw [show n-d+d=n by omega] at same
        change coinHere L (f^[n-d+t] s)=false at silent
        rw [←same,found] at silent
        contradiction

private theorem aligned (scan : OracleScanSpec) {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (tag : ℕ→ℕ→ℕ) (s : HostCursor w) (start : s.machine.cpu.coinPos=0) (ω : ℕ→BitVec w) (t : ℕ) :
    let f:=hostTick L ops last ω;let ask:=hostOracle (w:=w) L ops last tag;
    let H:=history f (coinHere L) (fun u=>tag u.operation u.machine.cpu.pc) s t;
    Prefix f L (chronologicalLanes ask s ω H.length) (f^[t] s) H := by
  let f:=hostTick L ops last ω
  let ask:=hostOracle (w:=w) L ops last tag
  let lab:=fun (u : HostCursor w)=>tag u.operation u.machine.cpu.pc
  let H:=history f (coinHere L) lab s
  change Prefix f L (chronologicalLanes ask s ω (H t).length) (f^[t] s) (H t)
  induction t with
  | zero => exact ⟨start,fun _=>rfl,⟨0,rfl,by omega⟩⟩
  | succ t ih =>
    let c:=f^[t] s
    let z:=chronologicalLanes ask s ω (H t).length
    change Prefix f L z c (H t) at ih
    have update:H (t+1)=H t++(if coinHere L c then [lab c] else []) := history_succ ..
    rw [Function.iterate_succ_apply']
    change Prefix f L (chronologicalLanes ask s ω (H (t+1)).length) (f c) (H (t+1))
    cases hc:coinHere L c with
    | false =>
      simp only [hc,Bool.false_eq_true,if_false,List.append_nil] at update
      rw [update]
      obtain ⟨d,endGap,quiet⟩:=ih.interval
      refine ⟨(silentPos L ops last ω c hc).trans ih.cursor,ih.counts,⟨d+1,?_,?_⟩⟩
      · rw [Function.iterate_succ_apply',endGap]
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with smaller|equal
        · exact quiet i smaller
        · subst i;rw [endGap];exact hc
    | true =>
      simp only [hc,if_true] at update
      obtain ⟨q,(hq : ask z.state=some q),(label : q.lane=lab c),resume⟩:=atCoin scan L ops last tag ω z c (H t) ih hc
      rw [update]
      have hz:chronologicalLanes ask s ω ((H t++[lab c]).length)=z.feed q (ω (H t).length) := by
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,chronologicalLanes]
        change laneSupply ask z (ω (H t).length)=_
        simp [laneSupply,hq]
      rw [hz]
      refine ⟨?_,?_,⟨0,?_,by omega⟩⟩
      · change (hostTick L ops last ω c).machine.cpu.coinPos=_
        simp [coinIncrements _ _ _ _ _ hc,ih.cursor]
      · intro b
        by_cases hit:b=q.lane
        · subst b;simp [LaneCursor.feed,ih.counts,label]
        · have distinct:b≠lab c:=fun e=>hit (e.trans label.symm)
          simp [LaneCursor.feed,Function.update_of_ne hit,ih.counts,Ne.symm distinct]
      · change q.resume (ω (H t).length)=f c
        rw [←ih.cursor];exact resume

private theorem physicalCoins (scan : OracleScanSpec) {w : ℕ} (L : BankProgram)
    (ops : List (List ℕ)) (last : ℕ) (tag : ℕ→ℕ→ℕ) (s : HostCursor w) (start : s.machine.cpu.coinPos=0)
    (ω v : ℕ→BitVec w) (pairing : DemandMatches (pairedLaneDemand (hostOracle L ops last tag) s) ω v) :
    let ask:=hostOracle (w:=w) L ops last tag;let tick:=hostTick L ops last ω;let host:=fun t=>tick^[t] s;
    let label:=fun t=>tag (host t).operation (host t).machine.cpu.pc;
    let history:=fun t=>((List.range t).filter fun i=>coinHere L (host i)).map label;
    ∀ t, let H:=history t;let z:=virtualLanes ask s v H.length;
      (host t).machine.cpu.coinPos=H.length ∧ (∀ b,z.seen b=H.count b) ∧
      (ask z.state=none ↔ ∀ (m : ℕ), t ≤ m → coinHere L (host m)=false) ∧
      (coinHere L (host t)=true → ∃ q, ask z.state=some q ∧ q.lane=label t ∧
        ω (host t).machine.cpu.coinPos=v (Nat.pair (label t) (H.count (label t))) ∧
        q.resume (ω (host t).machine.cpu.coinPos)=host (t+1)) := by
  dsimp only
  intro t
  let f:=hostTick L ops last ω
  let ask:=hostOracle (w:=w) L ops last tag
  let now:=f^[t] s
  let H:=history f (coinHere L) (fun u=>tag u.operation u.machine.cpu.pc) s t
  let z:=chronologicalLanes ask s ω H.length
  have p : Prefix f L z now H := aligned scan L ops last tag s start ω t
  change now.machine.cpu.coinPos=H.length ∧ (∀ b,(virtualLanes ask s v H.length).seen b=H.count b) ∧
    (ask (virtualLanes ask s v H.length).state=none ↔ ∀ (m : ℕ), t ≤ m → coinHere L (f^[m] s)=false) ∧ _
  rw [←matchCall ask s ω v pairing H.length]
  refine ⟨p.cursor,p.counts,stoppedAt scan L ops last tag ω s t z H p,?_⟩
  intro hc
  obtain ⟨q,(hq : ask z.state=some q),who,resume⟩:=atCoin scan L ops last tag ω z now H p hc
  refine ⟨q,?_,who,?_,?_⟩
  · change ask (virtualLanes ask s v H.length).state=some q
    rw [←matchCall ask s ω v pairing H.length];exact hq
  · have key:demandAt (pairedLaneDemand ask s) ω H.length=some (z.key q) := by
      rw [requestAt];change (ask z.state).map (fun q=>z.key q)=_;rw [hq];rfl
    have word:=pairing H.length (z.key q) key
    change ω now.machine.cpu.coinPos=v (Nat.pair (tag now.operation now.machine.cpu.pc) (H.count _))
    rw [p.cursor,←who,←p.counts];exact word
  · change q.resume (ω now.machine.cpu.coinPos)=f^[t+1] s
    rw [Function.iterate_succ_apply'];exact resume


private theorem closedCoin {w : ℕ} (L : BankProgram) (u : HostCursor w) (closed : BankCompleted L u.machine) :
    coinHere L u=false := by
  obtain ⟨⟨j,mem⟩,_⟩:=closed;simp [coinHere,mem]

theorem solution {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) (last : ℕ) (valid : last ≤ ops.length) :
    let source : HostCursor w:=⟨0,bankInit w inp⟩;let tick:=hostTick L ops last ω;let host:=fun t=>tick^[t] source;
    (∀ t, let u:=host t; u.operation ≤ last ∧ ∃ c a,bankStart L ω inp ops u.operation=some c ∧
      u.machine=bankRun L ω c a ∧ ∀ b<a,¬BankCompleted L (bankRun L ω c b)) ∧
    (∀ i ≤ last,∀ c, bankStart L ω inp ops i=some c → ∃ t,host t=⟨i,c⟩) ∧
    (∀ out, bankOutput L ω inp ops last=some out ↔ ∃ a b c d,a ≤ b ∧ bankStart L ω inp ops last=some c ∧
      host a=⟨last,c⟩ ∧ BankCompleted L d ∧ (∀ r,host (b+r)=⟨last,d⟩) ∧
      out=d.cpu.output.drop c.cpu.output.length) ∧
    ∀ (_scan : OracleScanSpec) (tag : ℕ→ℕ→ℕ) (v : ℕ→BitVec w),
      let ask:=hostOracle L ops last tag;let g:=pairedLaneDemand ask source;
      DemandMatches g ω v → ∀ out,bankOutput L ω inp ops last=some out → ∃ t,
        (host t).operation=last ∧ BankCompleted L (host t).machine ∧
        (∀ m ≥ t,coinHere L (host m)=false) ∧
        demandAt g ω (host t).machine.cpu.coinPos=none ∧
        ask (virtualLanes ask source v (host t).machine.cpu.coinPos).state=none := by
  dsimp only
  let init:HostCursor w:=⟨0,bankInit w inp⟩
  let tick:=hostTick L ops last ω
  have timeline:=timelineBase L ω inp ops last valid
  refine ⟨timeline.1,timeline.2.1,timeline.2.2,?_⟩
  intro scan tag v pairing out observed
  let ask:=hostOracle (w:=w) L ops last tag
  obtain ⟨a,b,c,d,_,hs,began,closed,stopped,_⟩:=(timeline.2.2 out).1 observed
  have ended:tick^[b] init=⟨last,d⟩:=by simpa using stopped 0
  let H:=history tick (coinHere L) (fun u=>tag u.operation u.machine.cpu.pc) init b
  have counting:=physicalCoins scan L ops last tag init rfl ω v pairing b
  obtain ⟨(clock:(tick^[b] init).machine.cpu.coinPos=H.length),_,stop,_⟩:=counting
  have noFuture:∀ m ≥ b,coinHere L (tick^[m] init)=false:=by
    intro m hm;obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hm
    rw [hr];change coinHere L ((hostTick L ops last ω)^[b+r] init)=false
    change ∀ r,(hostTick L ops last ω)^[b+r] init=⟨last,d⟩ at stopped
    rw [stopped];exact closedCoin L _ closed
  have done:ask (virtualLanes ask init v H.length).state=none:=stop.2 noFuture
  have flat:demandAt (pairedLaneDemand ask init) ω H.length=none:=by
    rw [requestAt,matchCall ask init ω v pairing H.length,done];rfl
  refine ⟨b,congrArg HostCursor.operation ended,?_,noFuture,?_,?_⟩
  · change BankCompleted L (tick^[b] init).machine;rw [ended];exact closed
  · change demandAt (pairedLaneDemand ask init) ω (tick^[b] init).machine.cpu.coinPos=none;rw [clock];exact flat
  · change ask (virtualLanes ask init v (tick^[b] init).machine.cpu.coinPos).state=none;rw [clock];exact done
