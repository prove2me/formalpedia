-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_matched_job_coins
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:33:56.20914+00:00
-- url     : https://prove2.me/submissions/877fc56e-b061-4021-8fa9-2627dce93850

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Ledger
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

private theorem trace (scan : OracleScanSpec) {w : ℕ} (L : BankProgram)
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

end Ledger

private def put {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) : BankConfig w :=
  {c with cpu:={c.cpu.assign i v with pc:=loc}}

private def go {w : ℕ} (c : BankConfig w) (loc : ℕ) : BankConfig w :=
  {c with cpu:={c.cpu with pc:=loc}}

@[simp] private theorem readPut {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]

@[simp] private theorem readGo {w : ℕ} (c : BankConfig w) (loc a : ℕ) :
    (go c loc).cpu.mem a = c.cpu.mem a := rfl

private theorem next {w t : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c x y : BankConfig w}
    (h : bankRun L ω c t=x) (g : bankStep L ω x=y) : bankRun L ω c (t+1)=y := by
  change (bankStep L ω)^[t+1] c=_
  rw [Function.iterate_succ_apply']
  change bankStep L ω (bankRun L ω c t)=y
  rw [h]; exact g

private theorem addAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.add i j k))) (v : BitVec w) (hv : c.cpu.mem j+c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem subAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.sub i j k))) (v : BitVec w) (hv : c.cpu.mem j-c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem divAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.udiv i j k))) (v : BitVec w)
    (hv : BitVec.udiv (c.cpu.mem j) (c.cpu.mem k)=v) : bankStep L ω c = put c (ep+1) i v := by
  change c.cpu.mem j / c.cpu.mem k = v at hv
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem branchAt {w i ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.bltz i label))) (v : Bool)
    (hv : (c.cpu.mem i).msb=v) : bankStep L ω c = go c (if v then label else ep+1) := by
  cases v <;> simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go,hv]

private theorem jumpAt {w ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.jmp label))) : bankStep L ω c = go c label := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b < 2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a < b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a < b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega


private def readWord {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (xs : List ℕ) : BankConfig w :=
  {c with cpu := {c.cpu.assign i v with pc := loc, input := xs}}

@[simp] private theorem readWordReg {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (xs : List ℕ) (a : ℕ) :
    (readWord c loc i v xs).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,readWord,Config.assign,Function.update]

private theorem readAt {w i ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.read i))) (x : ℕ) (xs : List ℕ) (hi : c.cpu.input=x::xs) :
    bankStep L ω c = readWord c (ep+1) i (BitVec.ofNat w x) xs := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,readWord,Config.assign,hi]

private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl

private theorem preAt {θ : JobLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?)
    (i : ℕ) (hi : i < 16) : L[θ.entry+i]?=(θ.pre R.length)[i]? := by
  have hlen : (θ.pre R.length).length=16 := rfl
  have h := link i (by simp only [JobLayout.code,List.length_append,hlen]; omega)
  rw [h,JobLayout.code,List.getElem?_append_left (by simp only [List.length_append,hlen]; omega)]
  exact List.getElem?_append_left (by omega)

private theorem imageAt {θ : JobLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?)
    (ready : Bool) (i : ℕ) (hi : i < ((θ.image R.length ready).code R).length) :
    L[(θ.image R.length ready).entry+i]?=((θ.image R.length ready).code R)[i]? := by
  let n:=R.length+1+16*R.length
  have hpre : (θ.pre R.length).length=16 := rfl
  have hs (b : Bool) : ((θ.image R.length b).code R).length=n := by simp [CoroutineLayout.code,n]
  rw [hs] at hi
  cases ready with
  | false =>
    have he : (θ.image R.length false).entry+i=θ.entry+(16+i) := by simp [JobLayout.image]; omega
    rw [he,link _ (by simp only [JobLayout.code,List.length_append,hpre,hs]; omega),JobLayout.code]
    rw [List.getElem?_append_left (by simp only [List.length_append,hpre,hs]; omega)]
    rw [List.getElem?_append_right (by rw [hpre]; omega)]
    simp [hpre]
  | true =>
    have he : (θ.image R.length true).entry+i=θ.entry+(16+n+i) := by simp [JobLayout.image,n]; omega
    rw [he,link _ (by simp only [JobLayout.code,List.length_append,hpre,hs]; omega),JobLayout.code]
    rw [List.getElem?_append_right (by simp only [List.length_append,hpre,hs]; omega)]
    simp [List.length_append,hpre,hs]

private def ControllerReg (i : ℕ) := 2 ≤ i ∧ (i < 16 ∨ 22 ≤ i)

private structure Prepared {w : ℕ} (θ : JobLayout) (R : Program) (L : BankProgram) (ω : ℕ → BitVec w)
    (c : BankConfig w) (s : Config w) (t : ℕ) (h : List ℕ) : Prop where
  target : (bankRun L ω c t).cpu.pc=(θ.image R.length (!s.input.isEmpty)).entry
  words : JobInput (bankRun L ω c t) s h
  nonempty : h=[] → s.input=[]
  headWord : ∀ x xs, s.input=x::xs → (bankRun L ω c t).cpu.mem 1=BitVec.ofNat w x
  shortRaw : (bankRun L ω c t).cpu.input.length ≤ c.cpu.input.length
  regs : ∀ i, ControllerReg i → (bankRun L ω c t).cpu.mem i=c.cpu.mem i
  quiet : ∀ a ≤ t, let d:=bankRun L ω c a; d.cells=c.cells ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos


set_option linter.unusedSimpArgs false in
private theorem prepare {θ : JobLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]?)
    {w : ℕ} (ω : ℕ → BitVec w) (c : BankConfig w) (s : Config w) (h : List ℕ)
    (hp : c.cpu.pc=θ.entry) (h4 : c.cpu.mem 4=1) (h5 : c.cpu.mem 5=0)
    (hwidth : 5 < 2^(w-1)) (hraw : c.cpu.input.length+1 < 2^(w-1)) (input : JobInput c s h) :
    ∃ t ≤ 12, ∃ d, Prepared θ R L ω c s t d := by
  obtain ⟨hl,hh,hr,hslots,hs⟩:=input
  have bound : 1 < 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-1 ≤ w by omega)
    omega
  have r0 : bankRun L ω c 0=c := rfl
  cases h with
  | cons x ys =>
    have hx : c.cpu.mem 16 = BitVec.ofNat w x := by simpa using hslots 0 (by simp)
    simp only [List.length_cons] at hl hh
    have plen : s.input=x::(ys++c.cpu.input) := hs
    let c1:=put c (θ.entry+1) 19 (BitVec.ofNat w (ys.length))
    have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=θ.entry+0) hp (preAt link 0 (by decide)) (BitVec.ofNat w (ys.length)) (by rw [hh,h4]; simpa using BitVec.ofNat_sub_ofNat_of_le (ys.length+1) 1 bound (by omega)))
    let c2:=go c1 (θ.entry+2)
    have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=θ.entry+1) rfl (preAt link 1 (by decide)) false (by rw [(show c1.cpu.mem 19=BitVec.ofNat w (ys.length) by simp [c1])]; rw [show BitVec.ofNat w ys.length=BitVec.ofNat w (ys.length+1)-1 by simpa using (BitVec.ofNat_sub_ofNat_of_le (ys.length+1) 1 bound (by omega)).symm]; exact (smallDiff (w:=w) (ys.length+1) 1 (by omega) (by omega)).trans (by simp)))
    let c3:=put c2 (θ.entry+3) 1 (BitVec.ofNat w (x))
    have r3 : bankRun L ω c 3=c3 := next r2 (addAt (ep:=θ.entry+2) rfl (preAt link 2 (by decide)) (BitVec.ofNat w (x)) (by rw [(show c2.cpu.mem 16=BitVec.ofNat w (x) by simp [c2,c1,hx]),(show c2.cpu.mem 5=0 by simp [c2,c1,h5])]; simp))
    let c4:=go c3 (θ.image R.length true).entry
    have r4 : bankRun L ω c 4=c4 := next r3 (jumpAt (ep:=θ.entry+3) rfl (preAt link 3 (by decide)) )
    refine ⟨4,by decide,(x::ys),?_⟩
    constructor
    · rw [r4]; simp [plen,c4,go]
    · rw [r4]
      refine ⟨?_,?_,?_,?_,?_⟩
      · exact hl
      · simp [c4,c3,c2,c1,hh]
      · simp [c4,c3,c2,c1,put,readWord,go,Config.assign,Function.update,hr]
      · intro j hj
        have h19t : 16+j ≠ 19 := by simp only [List.length_cons] at hj; omega
        simp [c4,c3,c2,c1,h19t,show 16+j ≠ 1 by omega,hslots j hj]
      · simp [c4,c3,c2,c1,go,put,readWord,Config.assign,plen]
    · simp
    · intro y ys2 hy
      rw [plen] at hy
      have hxy := (List.cons.inj hy).1
      rw [r4]; simp [c4,c3,c2,c1,hxy]
    · rw [r4]; simp [c4,c3,c2,c1,go,put,readWord,Config.assign]
    · intro i hreg
      obtain ⟨hi,hj⟩:=hreg
      have h1t : i ≠ 1 := by omega
      have h16t : i ≠ 16 := by omega
      have h19t : i ≠ 19 := by omega
      have h20t : i ≠ 20 := by omega
      have h21t : i ≠ 21 := by omega
      rw [r4]; simp [c4,c3,c2,c1,h1t,h16t,h19t,h20t,h21t]
    · intro j hj
      interval_cases j
      · exact ⟨rfl,rfl,rfl⟩
      · rw [r1]; exact ⟨rfl,rfl,rfl⟩
      · rw [r2]; exact ⟨rfl,rfl,rfl⟩
      · rw [r3]; exact ⟨rfl,rfl,rfl⟩
      · rw [r4]; exact ⟨rfl,rfl,rfl⟩
  | nil =>
    simp only [List.length_nil] at hh
    cases rawin : c.cpu.input with
    | nil =>
      have plen : s.input=[] := by simpa [rawin] using hs
      simp only [rawin,List.length_nil] at hraw hr
      let c1:=put c (θ.entry+1) 19 ((BitVec.ofNat w (0)-1))
      have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=θ.entry+0) hp (preAt link 0 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [hh,h4]))
      let c2:=go c1 (θ.entry+4)
      have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=θ.entry+1) rfl (preAt link 1 (by decide)) true (by rw [(show c1.cpu.mem 19=(BitVec.ofNat w (0)-1) by simp [c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      let c3:=put c2 (θ.entry+5) 19 ((BitVec.ofNat w (0)-1))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=θ.entry+4) rfl (preAt link 4 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [(show c2.cpu.mem 20=BitVec.ofNat w (0) by simp [c2,c1,hr]),(show c2.cpu.mem 4=1 by simp [c2,c1,h4])]))
      let c4:=go c3 (θ.image R.length false).entry
      have r4 : bankRun L ω c 4=c4 := next r3 (branchAt (ep:=θ.entry+5) rfl (preAt link 5 (by decide)) true (by rw [(show c3.cpu.mem 19=(BitVec.ofNat w (0)-1) by simp [c3,c2,c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      refine ⟨4,by decide,[],?_⟩
      constructor
      · rw [r4]; simp [plen,c4,go]
      · rw [r4]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simp
        · simp [c4,c3,c2,c1,hh]
        · simp [c4,c3,c2,c1,put,readWord,go,Config.assign,Function.update,hr,rawin]
        · intro j hj
          simp at hj
        · simp [c4,c3,c2,c1,go,put,readWord,Config.assign,plen,rawin]
      · intro _; exact plen
      · intro y ys2 hy
        rw [plen] at hy
        contradiction
      · rw [r4]; simp [c4,c3,c2,c1,go,put,readWord,Config.assign,rawin]
      · intro i hreg
        obtain ⟨hi,hj⟩:=hreg
        have h1t : i ≠ 1 := by omega
        have h16t : i ≠ 16 := by omega
        have h19t : i ≠ 19 := by omega
        have h20t : i ≠ 20 := by omega
        have h21t : i ≠ 21 := by omega
        rw [r4]; simp [c4,c3,c2,c1,h1t,h16t,h19t,h20t,h21t]
      · intro j hj
        interval_cases j
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
    | cons x xs =>
      have plen : s.input=x::xs := by simpa [rawin] using hs
      simp only [rawin,List.length_cons] at hraw hr
      let c1:=put c (θ.entry+1) 19 ((BitVec.ofNat w (0)-1))
      have r1 : bankRun L ω c 1=c1 := next r0 (subAt (ep:=θ.entry+0) hp (preAt link 0 (by decide)) ((BitVec.ofNat w (0)-1)) (by rw [hh,h4]))
      let c2:=go c1 (θ.entry+4)
      have r2 : bankRun L ω c 2=c2 := next r1 (branchAt (ep:=θ.entry+1) rfl (preAt link 1 (by decide)) true (by rw [(show c1.cpu.mem 19=(BitVec.ofNat w (0)-1) by simp [c1])]; exact (smallDiff (w:=w) 0 1 (by omega) (by omega)).trans (by decide)))
      let c3:=put c2 (θ.entry+5) 19 (BitVec.ofNat w (xs.length))
      have r3 : bankRun L ω c 3=c3 := next r2 (subAt (ep:=θ.entry+4) rfl (preAt link 4 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [(show c2.cpu.mem 20=BitVec.ofNat w (xs.length+1) by simp [c2,c1,hr]),(show c2.cpu.mem 4=1 by simp [c2,c1,h4])]; simpa using BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 bound (by omega)))
      let c4:=go c3 (θ.entry+6)
      have r4 : bankRun L ω c 4=c4 := next r3 (branchAt (ep:=θ.entry+5) rfl (preAt link 5 (by decide)) false (by rw [(show c3.cpu.mem 19=BitVec.ofNat w (xs.length) by simp [c3,c2,c1])]; rw [show BitVec.ofNat w xs.length=BitVec.ofNat w (xs.length+1)-1 by simpa using (BitVec.ofNat_sub_ofNat_of_le (xs.length+1) 1 bound (by omega)).symm]; exact (smallDiff (w:=w) (xs.length+1) 1 (by omega) (by omega)).trans (by simp)))
      let c5:=readWord c4 (θ.entry+7) 1 (BitVec.ofNat w (x)) xs
      have r5 : bankRun L ω c 5=c5 := next r4 (readAt (ep:=θ.entry+6) rfl (preAt link 6 (by decide)) x xs (by simp [c4,c3,c2,c1,readWord,put,go,Config.assign,rawin]))
      let c6:=put c5 (θ.entry+8) 20 (BitVec.ofNat w (xs.length))
      have r6 : bankRun L ω c 6=c6 := next r5 (addAt (ep:=θ.entry+7) rfl (preAt link 7 (by decide)) (BitVec.ofNat w (xs.length)) (by rw [(show c5.cpu.mem 19=BitVec.ofNat w (xs.length) by simp [c5,c4,c3,c2,c1]),(show c5.cpu.mem 5=0 by simp [c5,c4,c3,c2,c1,h5])]; simp))
      let c7:=go c6 (θ.entry+9)
      have r7 : bankRun L ω c 7=c7 := next r6 (jumpAt (ep:=θ.entry+8) rfl (preAt link 8 (by decide)) )
      let c8:=put c7 (θ.entry+10) 16 (BitVec.ofNat w (x))
      have r8 : bankRun L ω c 8=c8 := next r7 (addAt (ep:=θ.entry+9) rfl (preAt link 9 (by decide)) (BitVec.ofNat w (x)) (by rw [(show c7.cpu.mem 1=BitVec.ofNat w (x) by simp [c7,c6,c5,c4,c3,c2,c1]),(show c7.cpu.mem 5=0 by simp [c7,c6,c5,c4,c3,c2,c1,h5])]; simp))
      let c9:=put c8 (θ.entry+11) 21 (1)
      have r9 : bankRun L ω c 9=c9 := next r8 (addAt (ep:=θ.entry+10) rfl (preAt link 10 (by decide)) (1) (by rw [(show c8.cpu.mem 4=1 by simp [c8,c7,c6,c5,c4,c3,c2,c1,h4]),(show c8.cpu.mem 5=0 by simp [c8,c7,c6,c5,c4,c3,c2,c1,h5])]; simp))
      let c10:=go c9 (θ.image R.length true).entry
      have r10 : bankRun L ω c 10=c10 := next r9 (jumpAt (ep:=θ.entry+11) rfl (preAt link 11 (by decide)) )
      refine ⟨10,by decide,[x],?_⟩
      constructor
      · rw [r10]; simp [plen,c10,go]
      · rw [r10]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simp
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hh]
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,put,readWord,go,Config.assign,Function.update,hr,rawin]
        · intro j hj
          have hj0 : j=0 := by simpa using hj
          subst j
          simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1]
        · simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,go,put,readWord,Config.assign,plen,rawin]
      · simp
      · intro y ys2 hy
        rw [plen] at hy
        have hxy := (List.cons.inj hy).1
        rw [r10]; simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,hxy]
      · rw [r10]; simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,go,put,readWord,Config.assign,rawin]
      · intro i hreg
        obtain ⟨hi,hj⟩:=hreg
        have h1t : i ≠ 1 := by omega
        have h16t : i ≠ 16 := by omega
        have h19t : i ≠ 19 := by omega
        have h20t : i ≠ 20 := by omega
        have h21t : i ≠ 21 := by omega
        rw [r10]; simp [c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,h1t,h16t,h19t,h20t,h21t]
      · intro j hj
        interval_cases j
        · exact ⟨rfl,rfl,rfl⟩
        · rw [r1]; exact ⟨rfl,rfl,rfl⟩
        · rw [r2]; exact ⟨rfl,rfl,rfl⟩
        · rw [r3]; exact ⟨rfl,rfl,rfl⟩
        · rw [r4]; exact ⟨rfl,rfl,rfl⟩
        · rw [r5]; exact ⟨rfl,rfl,rfl⟩
        · rw [r6]; exact ⟨rfl,rfl,rfl⟩
        · rw [r7]; exact ⟨rfl,rfl,rfl⟩
        · rw [r8]; exact ⟨rfl,rfl,rfl⟩
        · rw [r9]; exact ⟨rfl,rfl,rfl⟩
        · rw [r10]; exact ⟨rfl,rfl,rfl⟩


private theorem dispatchLink {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    (j : ℕ) (hj : j < R.length) : L[α.entry+j]?=some (.core (.bltz (α.base+j) (α.body R.length j))) := by
  rw [link j (by simp [CoroutineLayout.code]; omega)]
  simp [CoroutineLayout.code,hj,show j < R.length+1+16*R.length by omega]

private theorem outsideLink {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?) :
    L[α.entry+R.length]?=some (.core (.jmp α.stuck)) := by
  rw [link R.length (by simp [CoroutineLayout.code]; omega)]
  simp [CoroutineLayout.code,show R.length < R.length+1+16*R.length by omega]

private theorem slotLink {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    (p j : ℕ) (hp : p < R.length) (hj : j < 16) : L[α.body R.length p+j]?=some (α.slot R p j) := by
  let r:=R.length+1+16*p+j
  have hr : r < R.length+1+16*R.length := by dsimp [r]; omega
  have hh : α.body R.length p+j=α.entry+r := by dsimp [r,CoroutineLayout.body]; omega
  rw [hh,link r (by simpa [CoroutineLayout.code] using hr)]
  have big : R.length < r := by dsimp [r]; omega
  have hd : (r-R.length-1)/16 = p := by dsimp [r]; omega
  have hm : (r-R.length-1)%16 = j := by dsimp [r]; omega
  simp [CoroutineLayout.code,hr,show ¬r < R.length by omega,show r ≠ R.length by omega,hd,hm]

private theorem scan {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    {w : ℕ} (ω : ℕ → BitVec w) (c : BankConfig w) (p : ℕ)
    (hp : c.cpu.pc=α.entry) (marks : SourcePCMarks c α.base R.length p) (j : ℕ)
    (hj : j ≤ p) (hsize : j ≤ R.length) : bankRun L ω c j=go c (α.entry+j) := by
  induction j with
  | zero => simp [bankRun,go,←hp]
  | succ j ih =>
    have hr :=  ih (by omega) (by omega)
    have zero := marks j (by omega)
    simp only [if_neg (by omega : j ≠ p)] at zero
    have g := branchAt (c:=go c (α.entry+j)) (ω:=ω) (ep:=α.entry+j) rfl (dispatchLink link j (by omega)) false (by simp [zero])
    exact next hr g


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private theorem sourceFixed {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w)
    (fixed : step R η s=s) (n : ℕ) : run R η s n=s := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (step R η)^[n+1] s=s;rw [Function.iterate_succ_apply'];change step R η (run R η s n)=s;rw [ih,fixed]

private theorem failed {w : ℕ} (R : Program) (v : Config w) (nr : ¬jobRunning R v) (nb : ¬IsCompleted R v) :
    R[v.pc]?=none ∨ R[v.pc]?=some .halt := by
  cases h:R[v.pc]? with
  | none=>exact Or.inl rfl
  | some op=>
    cases op with
    | halt=>exact Or.inr rfl
    | read i=>
      have empty:v.input=[]:=by simpa [jobRunning,h] using nr
      exact (nb ⟨⟨i,h⟩,empty⟩).elim
    | _=>simp [jobRunning,h] at nr

private theorem sourceBefore {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (n : ℕ)
    (finish : IsCompleted R (run R η s n)) (early : ∀ i < n,¬IsCompleted R (run R η s i)) :
    ∀ i < n,jobRunning R (run R η s i) := by
  intro i hi
  by_contra fail
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hi.le
  have st:=failed R _ fail (early i hi)
  have fixed:step R η (run R η s i)=run R η s i := by
    rcases st with outside|halt
    · simp [step,outside]
    · simp [step,halt]
  have same:run R η s n=run R η s i := by
    rw [hr];change (step R η)^[i+r] s=_
    rw [Nat.add_comm i r,Function.iterate_add_apply]
    exact sourceFixed R η _ fixed r
  exact early i hi (same▸finish)

private structure LinkedJob (R : Program) (L : BankProgram) (θ : JobLayout) : Prop where
  link : ∀ i < (θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]?
  again : θ.advanced=θ.entry
  readAgain : θ.consumed=θ.entry
  base : 22 ≤ θ.base
  entry : ∀ j,L[θ.entry]?≠some (.core (.read j))
  returned : ∀ j,L[θ.blocked]?≠some (.core (.read j))
  trap : L[θ.stuck]?=some (.core (.jmp θ.stuck))

private theorem notBlocked {w : ℕ} (L : BankProgram) (c : BankConfig w) (pc : ℕ) (hp : c.cpu.pc=pc)
    (protect : ∀ j,L[pc]?≠some (.core (.read j))) : ¬BankCompleted L c := by
  rintro ⟨⟨i,cmd⟩,_⟩; rw [hp] at cmd;exact protect _ cmd

private theorem trapped {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (idx t : ℕ)
    (trap : L[idx]?=some (.core (.jmp idx))) (pc : (bankRun L ω c t).cpu.pc=idx) : ∀ j,¬BankCompleted L (bankRun L ω c j) := by
  let d:=bankRun L ω c t
  have pd:d.cpu.pc=idx:=pc
  have fixing (x : BankConfig w) (h:x.cpu.pc=idx) :bankStep L ω x=x := by
    cases x with
    | mk cpu cells=>
      cases cpu with
      | mk pc mem inp coins out written=>
        change pc=idx at h;subst pc
        simp [bankStep,step,trap,List.getElem?_map,BankInstr.coreOpcode]
  have fixed:bankStep L ω d=d:=fixing d pd
  have nb:¬BankCompleted L d:=notBlocked _ _ idx pc (fun j=>by rw [trap];intro bad;cases bad)
  intro j
  by_cases le:j ≤ t
  · exact noEarly L ω c t nb j le
  · obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (by omega : t ≤ j)
    rw [hr,runAdd];change ¬BankCompleted L (bankRun L ω d r);rw [bankFixed _ _ _ fixed];exact nb

private theorem compiled (R : Program) (cap slice : ℕ) (b : Fin 3) (live : Bool) (L : BankProgram) (loc : Label→ℕ)
    (atLabel : ∀ l i,i < (block R cap slice loc l).length → L[loc l+i]?=(block R cap slice loc l)[i]?) :
    let label:=if live then Label.liveImage b else .jobImage b;let ret:=if live then Label.liveDone else .serve;
    LinkedJob R L (sourceLayout R b (loc label) (loc label) (loc ret) (loc .trap) live) := by
  let label:=if live then Label.liveImage b else .jobImage b
  let ret:=if live then Label.liveDone else .serve
  let θ:=sourceLayout R b (loc label) (loc label) (loc ret) (loc .trap) live
  change LinkedJob R L θ
  have actual:block R cap slice loc label=θ.code R:=by cases live <;> rfl
  have entry0:(θ.code R)[0]?=some (.core (.sub 19 21 4)) := by rfl
  have startL:L[θ.entry]?=some (.core (.sub 19 21 4)):=by
    have h:=atLabel label 0 (by rw [actual];exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (List.mem_of_getElem? entry0)))
    change L[loc label+0]?=_ at h
    rw [Nat.add_zero,actual,entry0] at h;exact h
  have linkedImage : ∀ i < (θ.code R).length, L[θ.entry+i]?=(θ.code R)[i]? := by
    intro i hi;have h:=atLabel label i (by rwa [actual]);change L[loc label+i]?=_ at h;rw [actual] at h;exact h
  have trap : L[loc .trap]?=some (.core (.jmp (loc .trap))):=atLabel .trap 0 (by change 0 < 1;decide)
  refine ⟨linkedImage,rfl,rfl,?_,?_,?_,trap⟩
  · change 22 ≤ 128+b.val*R.length;omega
  · intro j;rw [startL];intro h;cases h
  · intro j
    cases live with
    | true=>
      have h:L[loc .liveDone]?=some (.core (.sub Reg.tmp Reg.booting Reg.one)):=atLabel .liveDone 0 (by change 0 < 3;decide)
      change L[loc .liveDone]?≠_;rw [h];intro bad;cases bad
    | false=>
      have h:L[loc .serve]?=some (.core (.sub Reg.tmp Reg.service Reg.one)):=atLabel .serve 0 (by change 0 < 7;decide)
      change L[loc .serve]?≠_;rw [h];intro bad;cases bad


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


private theorem reachesCoin {w : ℕ} (R : Program) (L : BankProgram) (θ : JobLayout)
    (link : ∀ i<(θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]?) (ω : ℕ→BitVec w) (c : BankConfig w) (s : Config w)
    (h : List ℕ) (wide:5<2^(w-1)) (fits:c.cpu.input.length+1<2^(w-1)) (pc:c.cpu.pc=θ.entry)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (base:22≤θ.base) (marks:SourcePCMarks c θ.base R.length s.pc)
    (inp:JobInput c s h) (z : ℕ) (coin:R[s.pc]?=some (.coin z)) :
    ∃ t,t≤R.length+14 ∧ let d:=bankRun L ω c t;d.cpu.pc=θ.entry+
      (16+(if !s.input.isEmpty then R.length+1+16*R.length else 0)+R.length+1+16*s.pc+1) ∧
      L[d.cpu.pc]?=some (.core (.coin 0)) ∧ d.cpu.coinPos=c.cpu.coinPos := by
  obtain ⟨a,ma,_,prep⟩:=prepare link ω c s h pc one zero wide fits inp
  let x:=bankRun L ω c a
  let α:=θ.image R.length (!s.input.isEmpty)
  have widthPos:0<w:=by
    by_contra neg
    have hz:w=0:=by omega
    rw [hz] at wide
    norm_num at wide
  have actual:=imageAt link (!s.input.isEmpty)
  have inside:s.pc<R.length:=(List.getElem?_eq_some_iff.mp coin).choose
  have marks':SourcePCMarks x α.base R.length s.pc:=by
    intro i hi;exact (prep.regs (θ.base+i) ⟨by omega,Or.inr (by omega)⟩).trans (marks i hi)
  have hscan:=scan actual ω x s.pc prep.target marks' s.pc le_rfl inside.le
  let ep:=α.body R.length s.pc
  let taken:=go x ep
  let cleared:=put taken (ep+1) (α.base+s.pc) 0
  have rsel:bankRun L ω x (s.pc+1)=taken:=by
    have marked:x.cpu.mem (α.base+s.pc)=(0:BitVec w)-1:=by simpa using marks' s.pc inside
    apply next hscan
    exact branchAt (ep:=α.entry+s.pc) rfl (dispatchLink actual s.pc inside) true (by change ((go x (α.entry+s.pc)).cpu.mem (α.base+s.pc)).msb=true;simp [marked,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes widthPos])
  have zero':x.cpu.mem 5=0:=(prep.regs 5 ⟨by decide,Or.inl (by decide)⟩).trans zero
  have rclear:bankRun L ω x (s.pc+2)=cleared:=next rsel (addAt (ep:=ep) rfl
    (by simpa [CoroutineLayout.slot,ep] using slotLink actual s.pc 0 inside (by decide)) _ (by simp [taken,zero']))
  have actualCoin:L[ep+1]?=some (.core (.coin 0)):=by
    simpa [CoroutineLayout.slot,VirtualStep.decode,VirtualStep.block,coin,ep] using slotLink actual s.pc 1 inside (by decide)
  have addr:cleared.cpu.pc=θ.entry+(16+(if !s.input.isEmpty then R.length+1+16*R.length else 0)+R.length+1+16*s.pc+1):=by
    change θ.entry+16+(if !s.input.isEmpty then R.length+1+16*R.length else 0)+R.length+1+16*s.pc+1=_;omega
  have both:bankRun L ω c (a+(s.pc+2))=cleared:=(runAdd L ω c a _).trans rclear
  refine ⟨a+(s.pc+2),by omega,?_⟩;dsimp only;rw [both]
  exact ⟨addr,actualCoin,(prep.quiet a le_rfl).2.2⟩

private theorem hostMoves {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (ω : ℕ→BitVec w)
    (init : HostCursor w) (r i : ℕ) (c : BankConfig w) (start:(hostTick L ops last ω)^[r] init=⟨i,c⟩)
    (t : ℕ) (openNow:¬BankCompleted L (bankRun L ω c t)) :
    (hostTick L ops last ω)^[t+r] init=⟨i,bankRun L ω c t⟩:=by
  rw [Function.iterate_add_apply,start];exact hostUntil L ω ops last i c t (fun j hj=>noEarly L ω c t openNow j hj.le)

private theorem tracedWord {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (tag : ℕ→ℕ→ℕ)
    (ω v : ℕ→BitVec w) (init : HostCursor w) (zero:init.machine.cpu.coinPos=0) (scanOK:OracleScanSpec)
    (paired:DemandMatches (pairedLaneDemand (hostOracle L ops last tag) init) ω v) (r op : ℕ) (c : BankConfig w)
    (reached:(hostTick L ops last ω)^[r] init=⟨op,c⟩) (atPC:L[c.cpu.pc]?=some (.core (.coin 0))) :
    let ask:=hostOracle (w:=w) L ops last tag;let t:=virtualLanes ask init v c.cpu.coinPos;let b:=tag op c.cpu.pc;
    ω c.cpu.coinPos=laneWords b v (t.seen b) ∧ (virtualLanes ask init v (c.cpu.coinPos+1)).seen=Function.update t.seen b (t.seen b+1) := by
  let f:=hostTick L ops last ω;let u:=f^[r] init;let ask:=hostOracle (w:=w) L ops last tag
  let H:=((List.range r).filter fun a=>coinHere L (f^[a] init)).map fun a=>tag (f^[a] init).operation (f^[a] init).machine.cpu.pc
  have data:=Ledger.trace scanOK L ops last tag init zero ω v paired r
  change u.machine.cpu.coinPos=H.length ∧ (∀ b,(virtualLanes ask init v H.length).seen b=H.count b) ∧ _ at data
  obtain ⟨pos,counts,_,request⟩:=data
  have whereNow:u=(⟨op,c⟩:HostCursor w):=reached
  have hit:coinHere L u=true:=by rw [whereNow];simp [coinHere,atPC]
  obtain ⟨q,hq,label,eq,_⟩:=request hit
  change ask (virtualLanes ask init v H.length).state=some q at hq
  change q.lane=tag u.operation u.machine.cpu.pc at label
  change ω u.machine.cpu.coinPos=v (Nat.pair (tag u.operation u.machine.cpu.pc) (H.count (tag u.operation u.machine.cpu.pc))) at eq
  rw [whereNow] at pos label eq;change c.cpu.coinPos=H.length at pos;change q.lane=tag op c.cpu.pc at label
  dsimp only;change ω c.cpu.coinPos=laneWords (tag op c.cpu.pc) v ((virtualLanes ask init v c.cpu.coinPos).seen _) ∧ _
  constructor
  · rw [pos,counts];rw [←pos];exact eq
  · have updated:(virtualLanes ask init v (H.length+1)).seen=Function.update (virtualLanes ask init v H.length).seen (tag op c.cpu.pc) ((virtualLanes ask init v H.length).seen (tag op c.cpu.pc)+1):=by
      rw [virtualLanes,hq];simp only [LaneCursor.feed,label]
    rw [pos];exact updated

namespace Sites
private def Coinless (xs : BankProgram) : Prop:=∀ d,.core (.coin d)∉xs
private theorem bareData (o : BankDataOp) (b : ℕ) : Coinless (o.block b) := by
  intro d
  cases o with
  | binary cmd i j k=>cases cmd <;>simp [BankDataOp.block,BankALU.code]
  | _=>simp [BankDataOp.block]
private theorem pieceCoin (o : VirtualStep) (b p : ℕ) (ret : ℕ→ℕ) (blocked stuck : ℕ) (ready expose : Bool) (i d : ℕ) :
    (o.block b p ret blocked stuck ready expose)[i]?.getD (.core .halt)=.core (.coin d) ↔
    i=0 ∧ d=0 ∧ ∃ x,o=.coin x := by
  constructor
  · intro h
    have read:(o.block b p ret blocked stuck ready expose)[i]?=some (.core (.coin d)) := by
      cases hv:(o.block b p ret blocked stuck ready expose)[i]? with
      | none=>rw [hv] at h;cases h
      | some v=>rw [hv] at h;exact congrArg some h
    have present:=List.mem_of_getElem? read
    cases o with
    | data x=>simp [VirtualStep.block] at present;exact (bareData x b d present).elim
    | branch | jump | halt | outside=>simp [VirtualStep.block] at present
    | input=>cases ready <;>simp [VirtualStep.block] at present
    | output=>cases expose <;>simp [VirtualStep.block] at present
    | coin x=>
      have dst:d=0:=by simpa [VirtualStep.block] using present
      cases i with
      | zero=>exact ⟨rfl,dst,x,rfl⟩
      | succ i=>
        simp only [VirtualStep.block,List.getElem?_cons_succ] at read
        have impossible:=List.mem_of_getElem? read
        simp at impossible
  · rintro ⟨rfl,rfl,x,rfl⟩;rfl

private theorem decodeCoin (raw : Option Instr) (x : ℕ) : VirtualStep.decode raw=.coin x ↔ raw=some (.coin x) := by
  cases raw with
  | none=>simp [VirtualStep.decode]
  | some instr=>cases instr <;>simp [VirtualStep.decode]

private theorem slotCoin (α : CoroutineLayout) (R : Program) (p i d : ℕ) :
    α.slot R p i=.core (.coin d) ↔ i=1 ∧ d=0 ∧ ∃ x,R[p]?=some (.coin x) := by
  constructor
  · intro h
    unfold CoroutineLayout.slot at h
    split at h
    · cases h
    · rename_i nz
      split at h
      · obtain ⟨indices,reg,x,hx⟩:=(pieceCoin _ _ _ _ _ _ _ _ _ _).1 h
        exact ⟨by omega,reg,x,(decodeCoin _ _).1 hx⟩
      · repeat' first | split at h | cases h
  · rintro ⟨rfl,rfl,x,h⟩
    simp [CoroutineLayout.slot,h,VirtualStep.decode,VirtualStep.block]

private theorem imageCoin (α : CoroutineLayout) (R : Program) (j d : ℕ) :
    (α.code R)[j]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ p x,R[p]?=some (.coin x) ∧ j=R.length+1+16*p+1 := by
  have size:(α.code R).length=R.length+1+16*R.length:=by simp [CoroutineLayout.code]
  constructor
  · intro h
    have bound: j<R.length+1+16*R.length:=size▸(List.getElem?_eq_some_iff.mp h).choose
    simp only [CoroutineLayout.code,List.getElem?_ofFn,dif_pos bound,Option.some.injEq] at h
    split at h
    · cases h
    · rename_i lower
      split at h
      · cases h
      · rename_i diff
        obtain ⟨off,dst,x,hx⟩:=(slotCoin _ _ _ _ _).1 h
        refine ⟨dst,_,x,hx,?_⟩
        have ar:=Nat.div_add_mod (j-R.length-1) 16
        omega
  · rintro ⟨rfl,p,x,atP,rfl⟩
    have hp:p<R.length:=(List.getElem?_eq_some_iff.mp atP).choose
    have inRange:R.length+1+16*p+1 < R.length+1+16*R.length:=by omega
    simp only [CoroutineLayout.code,List.getElem?_ofFn,dif_pos inRange,Option.some.injEq]
    rw [if_neg (by omega),if_neg (by omega)]
    apply (slotCoin _ _ _ _ _).2
    refine ⟨by omega,rfl,x,?_⟩
    rw [show (R.length+1+16*p+1-R.length-1)/16=p by omega];exact atP

private theorem preSilent (θ : JobLayout) (n : ℕ) : Coinless (θ.pre n) := by
  intro d;simp [JobLayout.pre,replayPayload]
private theorem jobImageCoin (θ : JobLayout) (R : Program) (j d : ℕ) :
    (θ.code R)[j]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ (ready : Bool) (p x : ℕ), R[p]?=some (.coin x) ∧
      j=16+(if ready then R.length+1+16*R.length else 0)+R.length+1+16*p+1 := by
  let n:=R.length
  let size:=n+1+16*n
  have lp:(θ.pre n).length=16:=rfl
  have li (ready : Bool):((θ.image n ready).code R).length=size:=by simp [CoroutineLayout.code,size,n]
  have splitIndex : (θ.code R)[j]? = if j<16 then (θ.pre n)[j]? else
      if j<16+size then ((θ.image n false).code R)[j-16]? else ((θ.image n true).code R)[j-(16+size)]? := by
    change (θ.pre n++(θ.image n false).code R++(θ.image n true).code R)[j]?=_
    simp only [List.getElem?_append,List.length_append,lp,li]
    by_cases h:j<16
    · simp [h,show j<16+size by omega]
    · by_cases hc:j<16+size <;>simp [h,hc]
  rw [splitIndex]
  constructor
  · intro h
    split at h
    · exact (preSilent θ n d (List.mem_of_getElem? h)).elim
    · rename_i mid
      split at h
      · obtain ⟨dst,p,x,hp,atj⟩:=(imageCoin _ _ _ _).1 h
        refine ⟨dst,false,p,x,hp,?_⟩;simp only [Bool.false_eq_true,if_false,Nat.add_zero];omega
      · obtain ⟨dst,p,x,hp,atj⟩:=(imageCoin _ _ _ _).1 h
        refine ⟨dst,true,p,x,hp,?_⟩;simp only [if_true];dsimp [size,n] at *;omega
  · rintro ⟨rfl,ready,p,x,hp,rfl⟩
    have pbound:p<n:=(List.getElem?_eq_some_iff.mp hp).choose
    cases ready with
    | false=>
      simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [if_neg (by omega), if_pos (by dsimp [size,n] at *;omega)]
      apply (imageCoin _ _ _ _).2;exact ⟨rfl,p,x,hp,by omega⟩
    | true=>
      simp only [if_true]
      rw [if_neg (by omega),if_neg (by dsimp [size,n] at *;omega)]
      apply (imageCoin _ _ _ _).2;exact ⟨rfl,p,x,hp,by dsimp [size,n];omega⟩
@[simp] private theorem noNil : Coinless [] :=by intro d;simp
@[simp] private theorem noCons (x : BankInstr) (xs : BankProgram) : Coinless (x::xs) ↔ (∀d,x≠.core (.coin d)) ∧ Coinless xs := by
  constructor
  · intro h;exact ⟨fun d e=>h d (by simp [e]),fun d e=>h d (by simp [e])⟩
  · rintro ⟨a,b⟩ d hit;rcases List.mem_cons.mp hit with same|tail
    · exact a d same.symm
    · exact b d tail
@[simp] private theorem noAppend (x y : BankProgram) : Coinless (x++y) ↔ Coinless x ∧ Coinless y :=by
  unfold Coinless;simp [List.mem_append,not_or,forall_and]
private theorem flatNo {α : Type} (xs : List α) (f : α→BankProgram) (h:∀i∈xs,Coinless (f i)) : Coinless (xs.flatMap f):=by
  intro d hit;obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp hit;exact h i hi d hx
@[simp] private theorem noLoad (d n : ℕ) : Coinless (loadNat d n) := by
  rw [loadNat,noCons];refine ⟨?_,flatNo _ _ ?_⟩
  · intro j h;cases h
  · intro i _;split <;>simp [inc]
@[simp] private theorem noMark (d n : ℕ) : Coinless (mark d n):=by
  intro j hit;obtain ⟨i,_,h⟩:=List.mem_map.mp hit;split at h <;>cases h
@[simp] private theorem noPick (r : ℕ) (loc : Label→ℕ) (image : Fin 3→Label) : Coinless (choose r loc image) :=by
  simp [choose,neg,dec,jump]
@[simp] private theorem noShift (xs : BankProgram) (base : ℕ) (h:Coinless xs) : Coinless (xs.map (BankInstr.offsetRegs base)) := by
  intro d hit;obtain ⟨i,hi,e⟩:=List.mem_map.mp hit
  cases i with
  | core cmd=>cases cmd with
    | coin q=>exact h q hi
    | _=>cases e
  | _=>cases e
private def silentSeed : Instr→Bool
  | .coin _ => false
  | _ => true
private theorem seedProof : seededSnapshot.all silentSeed=true:=by decide
private theorem workerSilent (α : CoroutineLayout) : Coinless (α.code seededSnapshot) := by
  intro d hit;obtain ⟨j,hj⟩:=List.getElem?_of_mem hit
  obtain ⟨_,p,x,yes,_⟩:=(imageCoin α seededSnapshot j d).1 hj
  have contra:=List.all_eq_true.mp seedProof _ (List.mem_of_getElem? yes)
  cases contra

private def imageLabel (mode b : Fin 3) : Label := if mode=0 then .liveImage b else if mode=1 then .initImage b else .jobImage b
private def modeOf : Label→Option (Fin 3×Fin 3)
  | .liveImage b=>some (0,b) | .initImage b=>some (1,b) | .jobImage b=>some (2,b) | _=>none
private theorem otherBlocksSilent (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (l : Label)
    (h:modeOf l=none) : Coinless (block R cap slice loc l) := by
  cases l with
  | workerImage=>exact workerSilent _
  | liveImage | initImage | jobImage=>cases h
  | _=>simp [block,replayIngress,phaseClockCode,retirementBankCode,leafPrefix,writeNext,popQueue,pushQueue,
         queuePop,queuePush,bgToJob,jobToBg,swapRegs,virtualWord,neg,jump,inc,dec,clear,NativeFIFO.copy,
         BankInstr.offsetRegs,Instr.offsetRegs]
private def offset (xs : List Label) (f : Label→BankProgram) (l : Label) :=
  ((xs.takeWhile (fun x=>decide (x≠l))).map (fun x=>(f x).length)).sum
private theorem offsetHead (x : Label) (xs : List Label) (f : Label→BankProgram) : offset (x::xs) f x=0:=by simp [offset]
private theorem offsetTail (x y : Label) (xs : List Label) (f : Label→BankProgram) (diff:x≠y) :
    offset (x::xs) f y=(f x).length+offset xs f y:=by simp [offset,diff]
private theorem locate (xs : List Label) (f : Label→BankProgram) (nodup:xs.Nodup) (pc : ℕ) (inRange:pc<(xs.flatMap f).length) :
    ∃ l∈xs, ∃ i<(f l).length,pc=offset xs f l+i := by
  induction xs generalizing pc with
  | nil=>simp at inRange
  | cons x xs ih=>
    by_cases first:pc<(f x).length
    · exact ⟨x,by simp,pc,first,by rw [offsetHead,Nat.zero_add]⟩
    · have range:pc-(f x).length<(xs.flatMap f).length:=by simp only [List.flatMap_cons,List.length_append] at inRange;omega
      obtain ⟨l,hl,i,hi,place⟩:=ih (List.nodup_cons.mp nodup).2 (pc-(f x).length) range
      have diff:x≠l:=by intro e;exact (List.nodup_cons.mp nodup).1 (e▸hl)
      exact ⟨l,List.mem_cons_of_mem _ hl,i,hi,by rw [offsetTail _ _ _ _ diff];omega⟩
private theorem ownerUnique (xs : List Label) (f : Label→BankProgram) (a b : Label) (ha:a∈xs) (hb:b∈xs)
    (pc : ℕ) (alo : offset xs f a ≤ pc) (ahi : pc<offset xs f a+(f a).length)
    (blo : offset xs f b ≤ pc) (bhi : pc<offset xs f b+(f b).length) :a=b := by
  induction xs generalizing pc with
  | nil=>simp at ha
  | cons x xs ih=>
    by_cases sa:x=a <;>by_cases sb:x=b
    · exact sa.symm.trans sb
    · subst a;rw [offsetHead,Nat.zero_add] at ahi;rw [offsetTail _ _ _ _ sb] at blo;omega
    · subst b;rw [offsetHead,Nat.zero_add] at bhi;rw [offsetTail _ _ _ _ sa] at alo;omega
    · rw [offsetTail _ _ _ _ sa] at alo ahi;rw [offsetTail _ _ _ _ sb] at blo bhi
      apply ih ((List.mem_cons.mp ha).resolve_left (Ne.symm sa)) ((List.mem_cons.mp hb).resolve_left (Ne.symm sb)) (pc-(f x).length) <;>omega

private theorem labelMembership (l : Label) : l∈labels := by
  cases l <;> first | decide | (rename_i b; fin_cases b <;> decide)
private theorem uniqueLabels : labels.Nodup := by decide
private theorem blockSize (R : Program) (cap initSteps : ℕ) (left right : Label→ℕ) (l : Label) :
    (block R cap initSteps left l).length=(block R cap initSteps right l).length := by
  cases l <;> simp [block,choose,sourceLayout,JobLayout.code,JobLayout.pre,CoroutineLayout.code,
    replayIngress,replayPayload,retirementBankCode,phaseClockCode]
private theorem computeAddresses (xs : List Label) (f : Label→ℕ) (n : ℕ) (l : Label) (nodup : xs.Nodup) (inside : l∈xs) :
    (labelOffsets (xs.map fun y=>(y,f y)) n).lookup l=some (n+((xs.takeWhile (fun x=>decide (x≠l))).map f).sum) := by
  induction xs generalizing n with
  | nil => simp at inside
  | cons x xs ih =>
    obtain ⟨xout,noTail⟩:=List.nodup_cons.mp nodup
    by_cases same:l=x
    · subst l; simp [labelOffsets,List.lookup]
    · have htail : l∈xs := (List.mem_cons.mp inside).resolve_left same
      have keyFalse : (l==x)=false := by change decide (l=x)=false; simp [same]
      simp [labelOffsets,List.lookup,keyFalse,Ne.symm same,ih _ noTail htail,Nat.add_assoc]


private theorem labelLocation (R : Program) (cap slice : ℕ) (l : Label) :
    let loc:=address R cap slice;loc l=offset labels (block R cap slice loc) l := by
  let loc:=address R cap slice
  let len:=fun k=>(block R cap slice (fun _=>0) k).length
  have pos : loc l=((labels.takeWhile (fun x=>decide (x≠l))).map len).sum := by
    have result:=computeAddresses labels len 0 l uniqueLabels (labelMembership l)
    change ((labelOffsets (labels.map fun x=>(x,len x)) 0).lookup l).getD 0=_
    rw [result];simp
  have share:len=fun k=>(block R cap slice loc k).length:=funext (fun k=>blockSize R cap slice _ loc k)
  rw [share] at pos;exact pos
private def localSite (n : ℕ) (ready : Bool) (p : ℕ) :=16+(if ready then n+1+16*n else 0)+n+1+16*p+1
private theorem atImage (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (mode b : Fin 3) (j d : ℕ) :
  (block R cap slice loc (imageLabel mode b))[j]?=some (.core (.coin d)) ↔ d=0 ∧
  ∃ (ready : Bool) (p x : ℕ), R[p]?=some (.coin x) ∧ j=localSite R.length ready p := by
  fin_cases mode <;>exact jobImageCoin _ _ _ _
private theorem whichMode (l : Label) (m b : Fin 3) (h:modeOf l=some (m,b)) : l=imageLabel m b := by
  cases l <;>simp [modeOf] at h <;>obtain ⟨rfl,rfl⟩:=h <;>rfl
private theorem disjointCode (R : Program) (cap slice : ℕ) (a b : Label) (pc : ℕ) :
    let loc:=address R cap slice;let f:=block R cap slice loc;
    loc a ≤ pc → pc < loc a+(f a).length → loc b ≤ pc → pc < loc b+(f b).length → a=b := by
  let loc:=address R cap slice;let f:=block R cap slice loc
  intro _ _ al ah bl bh
  have atA:loc a=offset labels f a:=labelLocation R cap slice a
  have atB:loc b=offset labels f b:=labelLocation R cap slice b
  exact ownerUnique labels f a b (labelMembership a) (labelMembership b) pc (atA▸al) (atA▸ah) (atB▸bl) (atB▸bh)
private theorem correctLane (R : Program) (cap slice : ℕ) (mode b : Fin 3) (pc : ℕ) :
    let loc:=address R cap slice;let l:=imageLabel mode b;
    loc l ≤ pc → pc < loc l+(block R cap slice loc l).length →
    ∀ k σ op,laneAt R cap slice k σ op pc=(if mode=0 then (liveScript k σ op).tag else (backgroundScript k σ op).tag) := by
  let loc:=address R cap slice
  intro _ l lo hi k σ op
  by_cases live:mode=0
  · subst mode
    have there:∃ x : Fin 3,loc (.liveImage x) ≤ pc ∧ pc<loc (.liveImage x)+(block R cap slice loc (.liveImage x)).length:=⟨b,lo,hi⟩
    simp [laneAt,there,loc] at *
  · have no:¬∃ x : Fin 3,loc (.liveImage x) ≤ pc ∧ pc<loc (.liveImage x)+(block R cap slice loc (.liveImage x)).length := by
      rintro ⟨x,al,ah⟩
      have same:=disjointCode R cap slice l (.liveImage x) pc lo hi al ah
      change imageLabel mode b=.liveImage x at same
      fin_cases mode <;> simp [imageLabel] at same live
    change (if (∃ x : Fin 3,loc (.liveImage x) ≤ pc ∧ pc<loc (.liveImage x)+(block R cap slice loc (.liveImage x)).length) then _ else _)=_
    rw [if_neg no,if_neg live]

private theorem labelsCoin (linked : LinkedProgramSpec) (R : Program) (cap slice : ℕ) :
    let L:=program R cap slice;let loc:=address R cap slice;
    let label:=fun (mode b : Fin 3)=>if mode=0 then Label.liveImage b else if mode=1 then .initImage b else .jobImage b;
    let site:=fun (mode b : Fin 3) (ready : Bool) (p : ℕ)=>loc (label mode b)+
      (16+(if ready then R.length+1+16*R.length else 0)+R.length+1+16*p+1);
    (∀ pc d,L[pc]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ (mode b : Fin 3) (ready : Bool) (p x : ℕ),
      R[p]?=some (.coin x) ∧ pc=site mode b ready p) ∧
    ∀ (mode b : Fin 3) (ready : Bool) (p x : ℕ),R[p]?=some (.coin x) → ∀ k σ op,
      laneAt R cap slice k σ op (site mode b ready p)=(if mode=0 then (liveScript k σ op).tag else (backgroundScript k σ op).tag) := by
  let loc:=address R cap slice;let L:=program R cap slice
  let f:=block R cap slice loc
  let site:=fun mode b ready p=>loc (imageLabel mode b)+localSite R.length ready p
  have atLabel : ∀ l i,i<(f l).length → L[loc l+i]?=(f l)[i]? := (linked R cap slice).2
  have inner (mode b : Fin 3) (ready : Bool) (p x : ℕ) (source:R[p]?=some (.coin x)) :
      localSite R.length ready p<(f (imageLabel mode b)).length ∧
      (f (imageLabel mode b))[localSite R.length ready p]?=some (.core (.coin 0)) := by
    have h:=(atImage R cap slice loc mode b (localSite R.length ready p) 0).2 ⟨rfl,ready,p,x,source,rfl⟩
    exact ⟨(List.getElem?_eq_some_iff.mp h).choose,h⟩
  dsimp only
  constructor
  · intro pc d
    change L[pc]?=some (.core (.coin d)) ↔ d=0 ∧ ∃ (mode b : Fin 3) (ready : Bool) (p x : ℕ),R[p]?=some (.coin x) ∧ pc=site mode b ready p
    constructor
    · intro atPC
      have size:pc<(labels.flatMap f).length:=(List.getElem?_eq_some_iff.mp atPC).choose
      obtain ⟨l,_,i,hi,place⟩:=locate labels f uniqueLabels pc size
      have pos:loc l=offset labels f l:=labelLocation R cap slice l
      rw [←pos] at place
      have value:(f l)[i]?=some (.core (.coin d)) := by rw [←atLabel l i hi,←place];exact atPC
      cases role:modeOf l with
      | none=>exact (otherBlocksSilent R cap slice loc l role d (List.mem_of_getElem? value)).elim
      | some tup=>
        obtain ⟨mode,b⟩:=tup;have il:=whichMode l mode b role;subst l
        obtain ⟨dst,ready,p,x,src,offsetI⟩:=(atImage R cap slice loc mode b i d).1 value
        exact ⟨dst,mode,b,ready,p,x,src,place.trans (congrArg (fun z=>loc (imageLabel mode b)+z) offsetI)⟩
    · rintro ⟨rfl,mode,b,ready,p,x,source,rfl⟩
      obtain ⟨bound,index⟩:=inner mode b ready p x source
      exact (atLabel _ _ bound).trans index
  · intro mode b ready p x source
    obtain ⟨size,_⟩:=inner mode b ready p x source
    apply correctLane R cap slice mode b (site mode b ready p)
    · exact Nat.le_add_right _ _
    · exact Nat.add_lt_add_left size _

end Sites

private theorem oneMatched {w : ℕ} (R : Program) (L : BankProgram) (θ : JobLayout)
    (link : ∀ i<(θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]?) (base:22≤θ.base)
    (ω v : ℕ→BitVec w) (ops : List (List ℕ)) (last : ℕ) (tag : ℕ→ℕ→ℕ) (init : HostCursor w)
    (zeroPos:init.machine.cpu.coinPos=0) (scanOK:OracleScanSpec) (op id : ℕ)
    (labels : ∀ p dst,R[p]?=some (.coin dst) → ∀ ready : Bool,
      tag op (θ.entry+(16+(if ready then R.length+1+16*R.length else 0)+R.length+1+16*p+1))=id)
    (paired:DemandMatches (pairedLaneDemand (hostOracle L ops last tag) init) ω v) (c : BankConfig w) (s : Config w)
    (h : List ℕ) (wide:5 < 2^(w-1)) (fits:c.cpu.input.length+1 < 2^(w-1)) (pc:c.cpu.pc=θ.entry)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (marks:SourcePCMarks c θ.base R.length s.pc)
    (inp:JobInput c s h) (reached:∃ r,(hostTick L ops last ω)^[r] init=⟨op,c⟩)
    (dst : ℕ) (coin:R[s.pc]?=some (.coin dst)) :
    let ask:=hostOracle (w:=w) L ops last tag;let seen:=fun r=>(virtualLanes ask init v r).seen;
    ω c.cpu.coinPos=laneWords id v (seen c.cpu.coinPos id) ∧ seen (c.cpu.coinPos+1)=Function.update (seen c.cpu.coinPos) id (seen c.cpu.coinPos id+1) := by
  obtain ⟨t,_,pcNow,coinNow,posNow⟩:=reachesCoin R L θ link ω c s h wide fits pc one zero base marks inp dst coin
  let d:=bankRun L ω c t
  have atD:L[d.cpu.pc]?=some (.core (.coin 0)):=coinNow
  have nb:¬BankCompleted L d:=by rintro ⟨⟨_,bad⟩,_⟩;rw [atD] at bad;cases bad
  obtain ⟨r,st⟩:=reached
  have endRun:=hostMoves L ops last ω init r op c st t nb
  have draw:=tracedWord L ops last tag ω v init zeroPos scanOK paired (t+r) op d endRun atD
  have lane:tag op d.cpu.pc=id:=by change tag op (bankRun L ω c t).cpu.pc=id;rw [pcNow];apply labels _ _ coin
  dsimp only at draw ⊢;rw [lane] at draw;change d.cpu.coinPos=c.cpu.coinPos at posNow;rw [posNow] at draw;exact draw

private def CoinAt {w : ℕ} (R : Program) (θ : JobLayout) (ω v : ℕ→BitVec w) (cnt : ℕ→ℕ→ℕ) (id : ℕ)
    (reached : BankConfig w→Prop) : Prop:=
  ∀ c s h,c.cpu.input.length+1 < 2^(w-1) → c.cpu.pc=θ.entry → c.cpu.mem 4=1 → c.cpu.mem 5=0 →
    SourcePCMarks c θ.base R.length s.pc → JobInput c s h → reached c → ∀ z,R[s.pc]?=some (.coin z) →
    ω c.cpu.coinPos=laneWords id v (cnt c.cpu.coinPos id) ∧ cnt (c.cpu.coinPos+1)=Function.update (cnt c.cpu.coinPos) id (cnt c.cpu.coinPos id+1)

private structure Ready {w : ℕ} (R : Program) (θ : JobLayout) (cnt : ℕ→ℕ→ℕ) (id : ℕ) (reached : BankConfig w→Prop)
    (c0 : BankConfig w) (s0 : Config w) (c : BankConfig w) (s : Config w) : Prop where
  occurs : reached c
  pc : c.cpu.pc=θ.entry
  raw : c.cpu.input.length+1 < 2^(w-1)
  one : c.cpu.mem 4=1
  zero : c.cpu.mem 5=0
  marks : SourcePCMarks c θ.base R.length s.pc
  input : ∃ h,JobInput c s h
  bank : ∀ a,c.cells (θ.bank,a)=s.mem a
  pos : c.cpu.coinPos=c0.cpu.coinPos+(s.coinPos-s0.coinPos)
  seen : cnt c.cpu.coinPos id=s.coinPos
  others : ∀ b≠id,cnt c.cpu.coinPos b=cnt c0.cpu.coinPos b

private theorem sourceNext {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (i : ℕ) : run R η s (i+1)=step R η (run R η s i) := Function.iterate_succ_apply' _ _ _
private theorem sourcePos {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (i : ℕ) : s.coinPos ≤ (run R η s i).coinPos :=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [sourceNext]
    apply ih.trans
    generalize (run R η s i)=x
    cases h:R[x.pc]? with
    | none=>simp [step,h]
    | some op=>cases op <;>simp [step,h,Config.assign] <;>split <;>simp
private theorem nonCoin {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (none:¬∃ z, R[s.pc]?=some (.coin z)) :
    (step R η s).coinPos=s.coinPos := by
  cases h:R[s.pc]? with
  | none=>simp [step,h]
  | some op=>cases op <;>try simp [step,h,Config.assign] <;>first | split <;>simp | exact (none ⟨_,h⟩).elim
private theorem ifRunning {w : ℕ} (θ : JobLayout) (R : Program) (s : Config w)
    (adv : θ.advanced=θ.entry) (cons : θ.consumed=θ.entry) (h : jobRunning R s) :
    θ.exit s.input (VirtualStep.decode R[s.pc]?)=θ.entry := by
  cases hr : R[s.pc]? with
  | none => simp [jobRunning,hr] at h
  | some i => cases i <;> simp_all [jobRunning,VirtualStep.decode,JobLayout.exit]

private theorem progressOne {w : ℕ} (R : Program) (L : BankProgram) (θ : JobLayout) (link : LinkedJob R L θ)
    (oneStep : StreamingJobStepSpec) (ω v : ℕ→BitVec w) (cnt : ℕ→ℕ→ℕ) (id : ℕ) (atState : BankConfig w→Prop)
    (advance : ∀ c,atState c → ∀ t,¬BankCompleted L (bankRun L ω c t) → atState (bankRun L ω c t))
    (physical : CoinAt R θ ω v cnt id atState) (wide:5 < 2^(w-1)) (c0 : BankConfig w) (s0 : Config w)
    (c : BankConfig w) (s : Config w) (prior:s0.coinPos ≤ s.coinPos)
    (rep : Ready R θ cnt id atState c0 s0 c s) (working:jobRunning R s) :
    ∃ t,1 ≤ t ∧ t ≤ R.length+25 ∧ Ready R θ cnt id atState c0 s0 (bankRun L ω c t) (step R (laneWords id v) s) := by
  let η:=laneWords id v
  let y:=step R η s
  obtain ⟨h,head⟩:=rep.input
  have word (z : ℕ) (hc:R[s.pc]?=some (.coin z)) := physical c s h rep.raw rep.pc rep.one rep.zero rep.marks head rep.occurs z hc
  have pair (z : ℕ) (hc:R[s.pc]?=some (.coin z)):ω c.cpu.coinPos=η s.coinPos:=by
    rw [←rep.seen];exact (word z hc).1
  obtain ⟨t,hmin,hmax,ep,m,inp,close,bank,_,regs,_,pos,_⟩:=(oneStep θ R).2 L link.link w ω η c s h link.base wide rep.raw rep.pc rep.one rep.zero rep.marks head rep.bank pair
  let d:=bankRun L ω c t
  have ret:d.cpu.pc=θ.entry:=ep.trans (ifRunning θ R s link.again link.readAgain working)
  have nextSeen:cnt d.cpu.coinPos id=y.coinPos ∧ (∀ b≠id,cnt d.cpu.coinPos b=cnt c.cpu.coinPos b) ∧ s.coinPos ≤ y.coinPos:=by
    change d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos) at pos
    by_cases coin:∃ z,R[s.pc]?=some (.coin z)
    · obtain ⟨z,hz⟩:=coin
      have incr:y.coinPos=s.coinPos+1:=by simp [y,step,hz,Config.assign]
      have offset:d.cpu.coinPos=c.cpu.coinPos+1:=by rw [pos,incr];omega
      have updated:cnt (c.cpu.coinPos+1)=Function.update (cnt c.cpu.coinPos) id (cnt c.cpu.coinPos id+1):=(word z hz).2
      rw [offset,updated,incr];simp [rep.seen];intro b hb;exact Function.update_of_ne hb _ _
    · have cy:y.coinPos=s.coinPos:=nonCoin R η s coin
      have same:d.cpu.coinPos=c.cpu.coinPos:=by rw [pos,cy];simp
      rw [same,cy];exact ⟨rep.seen,fun _ _=>rfl,le_rfl⟩
  have keep (i:ℕ) (a:2 ≤ i) (b:i < 16):d.cpu.mem i=c.cpu.mem i:=regs i a (Or.inl b) (Or.inl (lt_of_lt_of_le (by omega) link.base))
  refine ⟨t,hmin,hmax,advance c rep.occurs t (notBlocked L d _ ret link.entry),ret,?_,(keep 4 (by decide) (by decide)).trans rep.one,
    (keep 5 (by decide) (by decide)).trans rep.zero,m,inp,bank,?_,nextSeen.1,fun b hb=>(nextSeen.2.1 b hb).trans (rep.others b hb)⟩
  · have :=rep.raw;change d.cpu.input.length ≤ c.cpu.input.length at close;change d.cpu.input.length+1<2^(w-1);omega
  · change d.cpu.coinPos=c0.cpu.coinPos+(y.coinPos-s0.coinPos)
    change d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos) at pos
    rw [pos,rep.pos];have :=nextSeen.2.2;omega

private theorem priorRunning {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (i z : ℕ) (coin:R[(run R η s i).pc]?=some (.coin z)) :
    ∀ a < i,jobRunning R (run R η s a) := by
  intro a ha
  by_contra stalled
  let u:=run R η s a
  change ¬jobRunning R u at stalled
  have fixed:step R η u=u:=by
    cases h:R[u.pc]? with
    | none=>simp [step,h]
    | some op=>cases op <;>simp_all [jobRunning,step]
  obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le ha.le
  have sti:run R η s i=u:=by
    rw [hm];change (step R η)^[a+m] s=_;rw [Nat.add_comm a m,Function.iterate_add_apply];exact sourceFixed R η u fixed m
  rw [sti] at coin;exact stalled (by simp [jobRunning,coin])

private theorem follow {w : ℕ} (R : Program) (L : BankProgram) (θ : JobLayout) (link : LinkedJob R L θ)
    (oneStep : StreamingJobStepSpec) (ω v : ℕ→BitVec w) (cnt : ℕ→ℕ→ℕ) (id : ℕ) (atState : BankConfig w→Prop)
    (advance : ∀ c,atState c → ∀ t,¬BankCompleted L (bankRun L ω c t) → atState (bankRun L ω c t))
    (physical : CoinAt R θ ω v cnt id atState) (wide:5 < 2^(w-1)) (c : BankConfig w) (s : Config w)
    (entry : Ready R θ cnt id atState c s c s) :
    let η:=laneWords id v;
    (∀ n,(∀ i < n,jobRunning R (run R η s i)) → ∃ t,n≤t ∧ t≤n*(R.length+25) ∧
      Ready R θ cnt id atState c s (bankRun L ω c t) (run R η s n)) ∧
    ∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos := by
  let η:=laneWords id v
  have successive (n : ℕ) (work:∀ i < n,jobRunning R (run R η s i)) : ∃ t,n≤t ∧ t≤n*(R.length+25) ∧
      Ready R θ cnt id atState c s (bankRun L ω c t) (run R η s n):=by
    induction n with
    | zero=>exact ⟨0,le_rfl,by omega,entry⟩
    | succ n ih=>
      obtain ⟨t,mt,bt,ready⟩:=ih (fun i hi=>work i (by omega))
      obtain ⟨u,mu,bu,done⟩:=progressOne R L θ link oneStep ω v cnt id atState advance physical wide c s (bankRun L ω c t) (run R η s n) (sourcePos R η s n) ready (work n (by omega))
      refine ⟨t+u,by omega,by rw [Nat.succ_mul];omega,?_⟩
      rw [runAdd,sourceNext];exact done
  refine ⟨successive,?_⟩
  intro i z coin
  obtain ⟨t,_,_,ready⟩:=successive i (priorRunning R η s i z coin)
  obtain ⟨h,head⟩:=ready.input
  have draw:=physical (bankRun L ω c t) (run R η s i) h ready.raw ready.pc ready.one ready.zero ready.marks head ready.occurs z coin
  rw [←ready.pos,←ready.seen];exact draw.1

theorem solution (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (R : Program) (cap slice k : ℕ) (σ : List Op) (last op : ℕ) (mode b : Fin 3) :
    let L:=program R cap slice;let loc:=address R cap slice;let name:=if mode=0 then Label.liveImage b else if mode=1 then .initImage b else .jobImage b;
    let id:=if mode=0 then (liveScript k σ op).tag else (backgroundScript k σ op).tag;
    ∀ (w : ℕ) (ω v : ℕ→BitVec w),let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k;
      let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω;let η:=laneWords id v;
      DemandMatches (pairedLaneDemand ask init) ω v → ∀ (c : BankConfig w) (s : Config w) (header : List ℕ),
      (∃ t,tick^[t] init=⟨op,c⟩) → 5<2^(w-1) → c.cpu.input.length+1<2^(w-1) → c.cpu.pc=loc name →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → SourcePCMarks c (sourceMarks R b) R.length s.pc → JobInput c s header →
      (∀ a,c.cells (b.val,a)=s.mem a) → seen c.cpu.coinPos id=s.coinPos →
      (∀ dst,R[s.pc]?=some (.coin dst) → ω c.cpu.coinPos=η s.coinPos ∧
        seen (c.cpu.coinPos+1)=Function.update (seen c.cpu.coinPos) id (s.coinPos+1)) ∧
      (mode≠1 → (∀ i dst,R[(run R η s i).pc]?=some (.coin dst) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) ∧
        ∀ n,(∀ i < n,jobRunning R (run R η s i)) → ∃ t,n≤t ∧ t≤n*(R.length+25) ∧ let d:=bankRun L ω c t;let y:=run R η s n;
          (∃ a,tick^[a] init=⟨op,d⟩) ∧ d.cpu.pc=loc name ∧ SourcePCMarks d (sourceMarks R b) R.length y.pc ∧
          (∃ h,JobInput d y h) ∧ (∀ a,d.cells (b.val,a)=y.mem a) ∧
          d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos) ∧ seen d.cpu.coinPos id=y.coinPos ∧
          ∀ j≠id,seen d.cpu.coinPos j=seen c.cpu.coinPos j) := by
  intro L loc name id w ω v ask init seen tick η matched c s header reached wide fits pc one zero marks words bank counter
  let live:Bool:=decide (mode=0)
  let after:=if mode=0 then Label.liveDone else if mode=1 then .initDone else .serve
  let loop:=if mode=1 then Label.initTick else name
  let θ:=sourceLayout R b (loc name) (loc loop) (loc after) (loc .trap) live
  let labels:=laneAt R cap slice k σ
  let atState:=fun c : BankConfig w=>∃ t,tick^[t] init=⟨op,c⟩
  have high:22≤θ.base:=by change 22 ≤ 128+b.val*R.length;omega
  have actual:block R cap slice loc name=θ.code R:=by fin_cases mode <;>rfl
  have link:∀ i < (θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]? :=by
    intro i hi;have h:=(linked R cap slice).2 name i (by change i<(block R cap slice loc name).length;rwa [actual]);change L[loc name+i]?=(block R cap slice loc name)[i]? at h;rw [actual] at h;exact h
  have correct (p dst : ℕ) (coin:R[p]?=some (.coin dst)) (ready:Bool) :
      labels op (θ.entry+(16+(if ready then R.length+1+16*R.length else 0)+R.length+1+16*p+1))=id :=
    (Sites.labelsCoin linked R cap slice).2 mode b ready p dst coin k σ op
  have physical:CoinAt R θ ω v seen id atState:=by
    intro x y h fit xp xo xz xm xh occur z coin
    exact oneMatched R L θ link high ω v (σ.map Op.words) last labels init rfl scan op id correct matched x y h wide fit xp xo xz xm xh occur z coin
  constructor
  · intro dst coin
    have draw:=physical c s header fits pc one zero marks words reached dst coin
    rw [counter] at draw;exact draw
  · intro nonInit
    have labelEq:name=(if live then Label.liveImage b else .jobImage b):=by fin_cases mode <;>simp_all [name,live]
    have loopEq:loop=name:=by simp [loop,nonInit]
    have returnEq:after=(if live then Label.liveDone else .serve):=by fin_cases mode <;>simp_all [after,live]
    have jobLink:LinkedJob R L θ:=by
      have it:=compiled R cap slice b live L loc (linked R cap slice).2
      change LinkedJob R L (sourceLayout R b (loc (if live then Label.liveImage b else .jobImage b)) (loc (if live then Label.liveImage b else .jobImage b)) (loc (if live then Label.liveDone else .serve)) (loc .trap) live) at it
      dsimp only [θ];rw [loopEq,labelEq,returnEq];exact it
    have stepForward (x : BankConfig w) (prev:atState x) (t : ℕ) (ok:¬BankCompleted L (bankRun L ω x t)) :atState (bankRun L ω x t):=by
      obtain ⟨r,h⟩:=prev;exact ⟨t+r,hostMoves L _ last ω init r op x h t ok⟩
    have initial:Ready R θ seen id atState c s c s:=⟨reached,pc,fits,one,zero,marks,⟨header,words⟩,bank,by simp,counter,fun _ _=>rfl⟩
    obtain ⟨runs,draws⟩:=follow R L θ jobLink oneStep ω v seen id atState stepForward physical wide c s initial
    refine ⟨draws,?_⟩
    intro n working
    obtain ⟨t,mt,bt,image⟩:=runs n working
    exact ⟨t,mt,bt,image.occurs,image.pc,image.marks,image.input,image.bank,image.pos,image.seen,image.others⟩
