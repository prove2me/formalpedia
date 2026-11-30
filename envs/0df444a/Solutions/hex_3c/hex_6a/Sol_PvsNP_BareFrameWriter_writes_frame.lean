-- Prove2me | solution 1 for PvsNP.BareFrameWriter.writes_frame
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T06:57:11.857958+00:00
-- url     : https://prove2.me/submissions/93f6dc38-440c-4374-87dd-d0515e612f5c

import Definitions.hex_5a.hex_cd.Def_BarePacketFrameWriter

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace PvsNP.BareFrameWriter

open WorkBoundarySplice OnlineWindowShift

variable {Q Γ : Type} in
theorem Steps.append {M : Machine Q Γ} {a b c : Config Q Γ} {n m : ℕ}
    (first : Steps M a b n) (second : Steps M b c m) :
    Steps M a c (n+m) := by
  induction first with
  | refl => simpa only [Nat.zero_add] using second
  | next h _ ih => simpa only [Nat.add_right_comm] using .next h (ih second)

variable {C P : Type}

private theorem inside_frame (p : ℤ) (w : ℕ) (payload : ℕ → P) (i : ℤ)
    (near : p < i) (far : i < p+(w : ℤ)+1) :
    frame p w payload i = .data (payload (i-p-1).toNat) := by
  simp [frame,ne_of_gt near,ne_of_lt far,near,far]



private theorem same_write {A : Type} (data : ℤ → A) (p : ℤ) :
    write data p (data p) = data := by
  funext i
  by_cases atHead : i = p
  · subst i
    simp [write]
  · simp [write,atHead]

private theorem step_from {A S : Type} (M : Machine S A) (data : ℤ → A)
    (p : ℤ) (q q' : S) (symbol : A) (d : Motion)
    (command : M q (data p) = some (q',symbol,d)) :
    step M ⟨q,p,data⟩ = some ⟨q',d.shift p,write data p symbol⟩ := by
  simpa [step] using congrArg (Option.map (fun x : S × A × Motion =>
    Config.mk x.1 (x.2.2.shift p) (write data p x.2.1))) command

private theorem step_same {A S : Type} (M : Machine S A) (data : ℤ → A)
    (p : ℤ) (q q' : S) (d : Motion)
    (command : M q (data p) = some (q',data p,d)) :
    step M ⟨q,p,data⟩ = some ⟨q',d.shift p,data⟩ := by
  rw [step_from M _ _ _ _ _ _ command,same_write]

private theorem walk_right {A S : Type} (M : Machine S A) (data : ℤ → A) (q : S)
    (p : ℤ) (n : ℕ)
    (command : ∀ i : ℕ, i < n →
      M q (data (p+(i:ℤ))) = some (q,data (p+(i:ℤ)),.right)) :
    Steps M ⟨q,p,data⟩ ⟨q,p+(n:ℤ),data⟩ n := by
  induction n generalizing p with
  | zero => simpa using (Steps.refl (M := M) ⟨q,p,data⟩)
  | succ n ih =>
    have head : M q (data p) = some (q,data p,.right) := by
      simpa using command 0 (Nat.zero_lt_succ _)
    have tail := ih (p+1) (fun i h => by
      simpa only [Nat.cast_succ,add_assoc,add_comm,add_left_comm] using
        command (i+1) (Nat.succ_lt_succ h))
    have run := Steps.next (step_same M _ p q q .right head) tail
    simpa [Motion.shift,add_comm,add_left_comm,add_assoc] using run

private theorem walk_left {A S : Type} (M : Machine S A) (data : ℤ → A) (q : S)
    (p : ℤ) (n : ℕ)
    (command : ∀ i : ℕ, i < n →
      M q (data (p-(i:ℤ))) = some (q,data (p-(i:ℤ)),.left)) :
    Steps M ⟨q,p,data⟩ ⟨q,p-(n:ℤ),data⟩ n := by
  induction n generalizing p with
  | zero => simpa using (Steps.refl (M := M) ⟨q,p,data⟩)
  | succ n ih =>
    have head : M q (data p) = some (q,data p,.left) := by
      simpa using command 0 (Nat.zero_lt_succ _)
    have tail := ih (p-1) (fun i h => by
      rw [show p-1-(i:ℤ) = p-((i+1:ℕ):ℤ) by omega]
      exact command (i+1) (Nat.succ_lt_succ h))
    have run := Steps.next (step_same M _ p q q .left head) tail
    simpa [Motion.shift,show p-1-(n:ℤ) = p-((n+1:ℕ):ℤ) by omega] using run

private theorem start_bit (origin : ℤ) (b : Bool) (tail : List Bool) :
    bitsFrom origin (b::tail) (origin+1) = some b := by
  simp [bitsFrom,show origin < origin+1 by omega]

private theorem partial_near (p : ℤ) (done : List P) : partialFrame p done p = .near := by
  simp [partialFrame]

private theorem partial_right (p : ℤ) (done : List P) (i : ℕ) :
    partialFrame p done (p+(i:ℤ)+1) =
      match done[i]? with | some value => .data value | none => .blank := by
  simp [partialFrame,show p+(i:ℤ)+1 ≠ p by omega,
    show p < p+(i:ℤ)+1 by omega,show p+(i:ℤ)+1-p-1 = (i:ℤ) by omega]
  cases done[i]? <;> rfl

private theorem partial_is_near (p : ℤ) (done : List P) (i : ℤ) :
    partialFrame p done i = .near ↔ i = p := by
  by_cases same : i = p
  · subst i
    simp [partialFrame]
  · rw [partialFrame,if_neg same]
    simp only [same,iff_false]
    split
    · split <;> simp
    · simp

private theorem clear_head (stamp : ℤ → Option Bool → C) (clearBit : C → C)
    (clearLaw : ∀ i b, clearBit (stamp i b) = stamp i none)
    (scratch : ℤ → Cell P) (origin : ℤ) (b : Bool) (tail : List Bool) :
    write (tracks (stampLine stamp origin (b::tail)) scratch) (origin+1)
      (clearBit (stampLine stamp origin (b::tail) (origin+1)),scratch (origin+1)) =
      tracks (stampLine stamp (origin+1) tail) scratch := by
  funext i
  by_cases here : i = origin+1
  · subst i
    simp [write,tracks,stampLine,clearLaw,bitsFrom]
  · simp only [write,if_neg here,tracks,stampLine,Prod.mk.injEq,and_true]
    by_cases after : origin+1 < i
    · have first : origin < i := by omega
      have offset : (i-origin-1).toNat = (i-(origin+1)-1).toNat+1 := by omega
      rw [bitsFrom,if_pos first,bitsFrom,if_pos after,offset,List.getElem?_cons_succ]
    · have before : ¬origin < i := by omega
      simp [bitsFrom,before,after]

private theorem stamp_write_target (source : ℤ → C) (scratch : ℤ → Cell P)
    (p : ℤ) (c : Cell P) :
    write (tracks source scratch) p (source p,c) = tracks source (write scratch p c) := by
  funext i
  by_cases here : i = p
  · subst i; simp [write,tracks]
  · simp [write,tracks,here]

private theorem partial_append (p : ℤ) (done : List P) (value : P) :
    write (partialFrame p done) (p+(done.length:ℤ)+1) (.data value) =
      partialFrame p (done++[value]) := by
  funext i
  by_cases atHead : i = p+(done.length:ℤ)+1
  · subst i
    simp [write,partial_right]
  · rw [write,if_neg atHead]
    by_cases next : p < i
    · let j := (i-p-1).toNat
      have locate : i = p+(j:ℤ)+1 := by dsimp [j]; omega
      have neq : j ≠ done.length := by intro h; apply atHead; rw [locate,h]
      rw [locate,partial_right,partial_right]
      by_cases bound : j < done.length
      · rw [List.getElem?_append_left bound]
      · have beyond : done.length+1 ≤ j := by omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using beyond)]
    · by_cases here : i = p <;> simp [partialFrame,next,here]

private theorem complete_frame (p : ℤ) (done : List P) (payload : ℕ → P)
    (payloadOk : ∀ j : ℕ, j < done.length → done[j]? = some (payload j)) :
    write (partialFrame p done) (p+(done.length:ℤ)+1) .far = frame p done.length payload := by
  funext i
  by_cases far : i = p+(done.length:ℤ)+1
  · have near : p + (done.length:ℤ) + 1 ≠ p := by omega
    simp [frame,write,far,near]
  · rw [write,if_neg far]
    by_cases here : i = p
    · subst i
      simp [frame,partialFrame]
    · by_cases pos : p < i
      · let j := (i-p-1).toNat
        have locate : i = p+(j:ℤ)+1 := by dsimp [j]; omega
        by_cases js : j < done.length
        · have inside : i < p+(done.length:ℤ)+1 := by omega
          rw [inside_frame p done.length payload i pos inside]
          rw [locate,partial_right,payloadOk j js]
          have offset : ((p+(j:ℤ)+1)-p-1).toNat = j := by omega
          rw [offset]
        · have out : ¬i < p+(done.length:ℤ)+1 := by omega
          rw [frame,if_neg here,if_neg far,if_neg (by omega),locate,partial_right,
            List.getElem?_eq_none (Nat.le_of_not_gt js)]
      · simp [partialFrame,frame,here,far,pos]

variable (stamp : ℤ → Option Bool → C) (readBit : C → Option Bool)
  (clearBit : C → C) (decode : Packet → P)
  (readLaw : ∀ i b, readBit (stamp i b) = b)
  (clearLaw : ∀ i b, clearBit (stamp i b) = stamp i none)

local notation "prog" => machine readBit clearBit decode

include readLaw in
private theorem seek_from_round (p : ℤ) (done : List P) (bits : List Bool) :
    let origin := p+(4*done.length:ℕ)
    let data := tape stamp origin bits p done
    Steps prog ⟨.round,p,data⟩ ⟨.seek,origin+1,data⟩ (4*done.length+1) := by
  dsimp only
  let origin : ℤ := p+(4*done.length:ℕ)
  let data := tape stamp origin bits p done
  have h1 := step_same prog data p .round .seek .right (by rfl)
  have h2 := walk_right prog data .seek (p+1) (4*done.length) (fun i hi => by
    have tooEarly : ¬ origin < p+1+(i:ℤ) := by dsimp [origin]; omega
    have empty : readBit (data (p+1+(i:ℤ))).1 = none := by
      change readBit (stamp _ (bitsFrom origin bits _)) = none
      rw [readLaw,bitsFrom,if_neg tooEarly]
    simp [machine,empty])
  have locate : p+1+((4*done.length:ℕ):ℤ) = origin+1 := by dsimp [origin]; omega
  rw [locate] at h2
  exact Steps.next h1 h2

include readLaw clearLaw in
private theorem clear_transition (scratch : ℤ → Cell P) (origin : ℤ)
    (b : Bool) (tail : List Bool) (q q' : Phase P) (d : Motion)
    (cmd : ∀ cell : C, ∀ s : Cell P, readBit cell = some b →
      prog q (cell,s) = some (q',(clearBit cell,s),d)) :
    step prog ⟨q,origin+1,tracks (stampLine stamp origin (b::tail)) scratch⟩ =
      some ⟨q',d.shift (origin+1),tracks (stampLine stamp (origin+1) tail) scratch⟩ := by
  let source := stampLine stamp origin (b::tail)
  have read : readBit (source (origin+1)) = some b := by
    simp only [source,stampLine,readLaw,start_bit]
  rw [step_from prog (tracks source scratch) (origin+1) q q'
    (clearBit (source (origin+1)),scratch (origin+1)) d (cmd _ _ read)]
  rw [clear_head stamp clearBit clearLaw scratch origin b tail]

include readLaw clearLaw in
private theorem read_packet (scratch : ℤ → Cell P) (s : ℤ)
    (packet : Packet) (tail : List Bool) :
    Steps prog
      ⟨.seek,s+1,tracks (stampLine stamp s (packet.bits ++ tail)) scratch⟩
      ⟨.leftRead (.data (decode packet)),s+3,tracks (stampLine stamp (s+4) tail) scratch⟩ 4 := by
  rcases packet with ⟨a,b,c⟩
  have h0 := clear_transition stamp readBit clearBit decode readLaw clearLaw scratch s
    true (a::b::c::tail) .seek .read0 .right (by intro cell t h; simp [machine,h])
  have h1 := clear_transition stamp readBit clearBit decode readLaw clearLaw scratch (s+1)
    a (b::c::tail) .read0 (.read1 a) .right (by intro cell t h; simp [machine,h])
  have h2 := clear_transition stamp readBit clearBit decode readLaw clearLaw scratch (s+1+1)
    b (c::tail) (.read1 a) (.read2 a b) .right (by intro cell t h; simp [machine,h])
  have h3 := clear_transition stamp readBit clearBit decode readLaw clearLaw scratch (s+1+1+1)
    c tail (.read2 a b) (.leftRead (.data (decode (a,b,c)))) .left
    (by intro cell t h; simp [machine,h])
  have run := Steps.next h0 (Steps.next h1 (Steps.next h2 (Steps.next h3 (.refl _))))
  simpa only [Motion.shift,Packet.bits,List.cons_append,List.nil_append,
    show s+1+1+1+1 = s+4 by omega, show s+4-1 = s+3 by omega] using run

private theorem stamp_empty (origin : ℤ) :
    stampLine stamp origin [] = (fun i => stamp i none) := by
  funext i
  by_cases h : origin < i <;> simp [stampLine,bitsFrom,h]

include readLaw clearLaw in
private theorem read_end (scratch : ℤ → Cell P) (s : ℤ) :
    Steps prog ⟨.seek,s+1,tracks (stampLine stamp s [false]) scratch⟩
      ⟨.leftRead .far,s,tracks (fun i => stamp i none) scratch⟩ 1 := by
  have hs := clear_transition stamp readBit clearBit decode readLaw clearLaw scratch s false []
    .seek (.leftRead .far) .left (by intro cell t h; simp [machine,h])
  simpa [Motion.shift,stamp_empty stamp] using (Steps.next hs (Steps.refl _))

def afterDeposit (symbol : Cell P) : Phase P :=
  match symbol with | .far => .done | _ => .round

private theorem install (source : ℤ → C) (p : ℤ) (done : List P)
    (travel : ℕ) (symbol : Cell P) :
    let updated := write (partialFrame p done) (p+(done.length:ℤ)+1) symbol
    Steps prog ⟨.leftRead symbol,p+(travel:ℤ),tracks source (partialFrame p done)⟩
      ⟨afterDeposit symbol,p,tracks source updated⟩ (travel+2*done.length+3) := by
  dsimp only
  let oldScratch := partialFrame p done
  let oldTape := tracks source oldScratch
  let atDeposit : ℤ := p+(done.length:ℤ)+1
  let updated := write oldScratch atDeposit symbol
  let newTape := tracks source updated
  have h1 := walk_left prog oldTape (.leftRead symbol) (p+(travel:ℤ)) travel (fun i hi => by
    have off : p+(travel:ℤ)-(i:ℤ) ≠ p := by omega
    have notNear := mt (partial_is_near p done _).1 off
    simp only [oldTape,oldScratch,tracks]
    cases h : partialFrame p done (p+(travel:ℤ)-(i:ℤ)) <;> simp [machine,h] at *)
  have h1' : Steps prog ⟨.leftRead symbol,p+(travel:ℤ),oldTape⟩
      ⟨.leftRead symbol,p,oldTape⟩ travel := by simpa using h1
  have h2 := step_same prog oldTape p (.leftRead symbol) (.deposit symbol) .right (by
    simp [oldTape,oldScratch,tracks,machine,partial_near])
  have h3 := walk_right prog oldTape (.deposit symbol) (p+1) done.length (fun i hi => by
    have read : oldScratch (p+1+(i:ℤ)) = .data done[i] := by
      rw [show p+1+(i:ℤ) = p+(i:ℤ)+1 by omega]
      dsimp only [oldScratch]
      rw [partial_right,List.getElem?_eq_getElem hi]
    simp [oldTape,tracks,read,machine])
  have h3' : Steps prog ⟨.deposit symbol,p+1,oldTape⟩
      ⟨.deposit symbol,atDeposit,oldTape⟩ done.length := by
    simpa only [show p+1+(done.length:ℤ) = atDeposit by dsimp [atDeposit]; omega] using h3
  let finish := match symbol with | .far => true | _ => false
  have h4 : step prog ⟨.deposit symbol,atDeposit,oldTape⟩ =
      some ⟨.leftWritten finish,p+(done.length:ℤ),newTape⟩ := by
    have read : oldScratch atDeposit = .blank := by simp [oldScratch,atDeposit,partial_right]
    rw [step_from prog oldTape atDeposit (.deposit symbol) (.leftWritten finish)
      (source atDeposit,symbol) .left (by cases symbol <;> simp [oldTape,tracks,read,machine,finish])]
    rw [show Motion.left.shift atDeposit = p+(done.length:ℤ) by simp [atDeposit,Motion.shift]]
    rw [show oldTape = tracks source oldScratch by rfl, stamp_write_target]
  have preserved (i : ℤ) (below : i ≤ p+(done.length:ℤ)) : updated i = oldScratch i := by
    have off : i ≠ atDeposit := by dsimp [atDeposit]; omega
    simp [updated,write,off]
  have h5 := walk_left prog newTape (.leftWritten finish) (p+(done.length:ℤ)) done.length
    (fun i hi => by
      have off : p+(done.length:ℤ)-(i:ℤ) ≠ p := by omega
      have keep := preserved (p+(done.length:ℤ)-(i:ℤ)) (by omega)
      have notNear := mt (partial_is_near p done _).1 off
      simp only [newTape,tracks,keep]
      dsimp only [oldScratch]
      cases h : partialFrame p done (p+(done.length:ℤ)-(i:ℤ)) <;> simp [machine,h] at *)
  have h5' : Steps prog ⟨.leftWritten finish,p+(done.length:ℤ),newTape⟩
      ⟨.leftWritten finish,p,newTape⟩ done.length := by simpa using h5
  have h6 := step_same prog newTape p (.leftWritten finish) (afterDeposit symbol) .stay (by
    rw [show newTape p = (source p,.near) by
      simp [newTape,tracks,preserved p (by omega),oldScratch,partial_near]]
    cases symbol <;> rfl)
  have h6' : Steps prog ⟨.leftWritten finish,p,newTape⟩ ⟨afterDeposit symbol,p,newTape⟩ 1 :=
    Steps.next h6 (.refl _)
  have h2' : Steps prog ⟨.leftRead symbol,p,oldTape⟩ ⟨.deposit symbol,p+1,oldTape⟩ 1 :=
    Steps.next h2 (.refl _)
  have h4' : Steps prog ⟨.deposit symbol,atDeposit,oldTape⟩
      ⟨.leftWritten finish,p+(done.length:ℤ),newTape⟩ 1 := Steps.next h4 (.refl _)
  have run := h1'.append (h2'.append (h3'.append (h4'.append (h5'.append h6'))))
  convert run using 1; omega

include readLaw clearLaw in
private theorem packet_round (p : ℤ) (done : List P) (packet : Packet) (tail : List Bool) :
    let s := p+(4*done.length:ℕ)
    Steps prog ⟨.round,p,tape stamp s (packet.bits++tail) p done⟩
      ⟨.round,p,tape stamp (p+(4*(done++[decode packet]).length:ℕ)) tail p
        (done++[decode packet])⟩ (10*done.length+11) := by
  dsimp only
  let k := done.length
  let s : ℤ := p+(4*k:ℕ)
  have scan := seek_from_round stamp readBit clearBit decode readLaw p done (packet.bits++tail)
  have read := read_packet stamp readBit clearBit decode readLaw clearLaw
    (partialFrame p done) s packet tail
  have place := install readBit clearBit decode (stampLine stamp (s+4) tail) p done (4*k+3)
    (.data (decode packet))
  have hpos : p+((4*k+3:ℕ):ℤ) = s+3 := by dsimp [s]; omega
  have hsource : s+4 = p+(4*(done++[decode packet]).length:ℕ) := by simp [s,k]; omega
  rw [hpos] at place
  dsimp only [afterDeposit] at place
  rw [partial_append] at place
  have run := scan.append (read.append place)
  have ticks : (4*done.length+1) + (4+(4*k+3+2*done.length+3)) = 10*done.length+11 := by dsimp [k]; omega
  simpa only [tape,hsource,ticks] using run

include readLaw clearLaw in
private theorem end_round (p : ℤ) (done : List P) :
    let s := p+(4*done.length:ℕ)
    Steps prog ⟨.round,p,tape stamp s [false] p done⟩
      ⟨.done,p,tracks (fun i => stamp i none)
        (write (partialFrame p done) (p+(done.length:ℤ)+1) .far)⟩ (10*done.length+5) := by
  dsimp only
  let k := done.length
  let s : ℤ := p+(4*k:ℕ)
  have scan := seek_from_round stamp readBit clearBit decode readLaw p done [false]
  have read := read_end stamp readBit clearBit decode readLaw clearLaw (partialFrame p done) s
  have place := install readBit clearBit decode (fun i => stamp i none) p done (4*k) .far
  have run := scan.append (read.append place)
  have ticks : (4*done.length+1) + (1+(4*k+2*done.length+3)) = 10*done.length+5 := by dsimp [k]; omega
  simpa only [afterDeposit,ticks] using run

private def workTicks (done pending : ℕ) : ℕ :=
  5*pending*pending+16*pending+10*done*(pending+1)+5

include readLaw clearLaw in
private theorem remaining (p : ℤ) (done : List P) (pending : List Packet) :
    let values := done++pending.map decode
    Steps prog ⟨.round,p,tape stamp (p+(4*done.length:ℕ)) (packetBits pending) p done⟩
      ⟨.done,p,tracks (fun i => stamp i none)
        (write (partialFrame p values) (p+(values.length:ℤ)+1) .far)⟩
      (workTicks done.length pending.length) := by
  induction pending generalizing done with
  | nil =>
    simpa [packetBits,workTicks] using end_round stamp readBit clearBit decode readLaw clearLaw p done
  | cons packet tail ih =>
    have round := packet_round stamp readBit clearBit decode readLaw clearLaw p done packet
      (packetBits tail)
    have rest := ih (done++[decode packet])
    have run := round.append rest
    have ticks : workTicks done.length (tail.length+1) =
        10*done.length+11 + workTicks (done.length+1) tail.length := by unfold workTicks; ring
    simpa [packetBits,List.flatMap_cons,List.append_assoc,ticks] using run

include readLaw clearLaw in
theorem writes_frame (p : ℤ) (packets : List Packet) (payload : ℕ → P)
    (payloadOk : ∀ j : ℕ, j < packets.length → (packets.map decode)[j]? = some (payload j)) :
    Steps prog
      ⟨.start,p,tracks (stampLine stamp p (packetBits packets)) (fun _ => .blank)⟩
      ⟨.done,p,tracks (fun i => stamp i none) (frame p packets.length payload)⟩
      (clock packets.length) := by
  let source := stampLine stamp p (packetBits packets)
  have setup : write (fun _ : ℤ => (Cell.blank : Cell P)) p .near = partialFrame p [] := by
    funext i
    by_cases atHead : i = p <;> simp [write,partialFrame,atHead]
  have command := step_from prog (tracks source (fun _ => .blank)) p .start .round
    (source p,.near) .stay (by rfl)
  rw [stamp_write_target,setup] at command
  have runTail := remaining stamp readBit clearBit decode readLaw clearLaw p [] packets
  have first := Steps.next command (by
    simpa [tape,Motion.shift,source] using runTail :
    Steps prog ⟨.round,Motion.stay.shift p,tracks source (partialFrame p [])⟩
      ⟨.done,p,tracks (fun i => stamp i none)
        (write (partialFrame p (packets.map decode))
          (p+((packets.map decode).length:ℤ)+1) .far)⟩ (workTicks 0 packets.length))
  have full := complete_frame p (packets.map decode) payload (by simpa using payloadOk)
  rw [full] at first
  simpa [source,workTicks,clock] using first

#print axioms writes_frame

end PvsNP.BareFrameWriter

open PvsNP PvsNP.WorkBoundarySplice PvsNP.OnlineWindowShift PvsNP.BareFrameWriter

variable {C P : Type} in
theorem solution (stamp : ℤ → Option Bool → C)
    (readBit : C → Option Bool) (clearBit : C → C) (decode : Packet → P)
    (readLaw : ∀ i b, readBit (stamp i b) = b)
    (clearLaw : ∀ i b, clearBit (stamp i b) = stamp i none)
    (p : ℤ) (packets : List Packet) (payload : ℕ → P)
    (payloadOk : ∀ j : ℕ, j < packets.length → (packets.map decode)[j]? = some (payload j)) :
    Steps (machine readBit clearBit decode)
      ⟨.start,p,tracks (stampLine stamp p (packetBits packets)) (fun _ => .blank)⟩
      ⟨.done,p,tracks (fun i => stamp i none) (frame p packets.length payload)⟩
      (clock packets.length) :=
  PvsNP.BareFrameWriter.writes_frame stamp readBit clearBit decode readLaw clearLaw p packets payload payloadOk

#print axioms solution
