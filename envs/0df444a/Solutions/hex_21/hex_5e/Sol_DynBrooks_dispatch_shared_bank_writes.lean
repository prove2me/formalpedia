-- Prove2me | solution 1 for DynBrooks.dispatch_shared_bank_writes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:37:05.381717+00:00
-- url     : https://prove2.me/submissions/d285ccc9-d229-476f-9244-dfa8a5a4ba86

import Definitions.hex_ec.hex_5a.Def_DynBrooks_ChangingBankWrites

open DynBrooks DynApproxIdx.Main

private def destination : Instr → Option ℕ
  | .one i | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha

private theorem simpleReadNever {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X)
    (t : ℕ) (ht : t<X.length) : ¬ IsCompleted P (run P ω c t) := by
  rintro ⟨⟨a,hr⟩,_⟩
  rw [(straight ω c link hpc h _ (by omega)).1,link _ ht,List.getElem?_eq_getElem ht] at hr
  have hh : X[t] = .read a := Option.some.inj hr
  obtain ⟨d,_,he⟩ := h X[t] (List.getElem_mem ht)
  rw [hh] at he
  cases he

private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2

private def gateTemps : Finset ℕ := {0,12,14,16}

private structure Quiet {w} (s d : Config w) (T : Finset ℕ) : Prop where
  mem : ∀ a∉T,d.mem a=s.mem a
  input : d.input=s.input
  output : d.output=s.output
  coins : d.coinPos=s.coinPos

private theorem Quiet.self {w} (s : Config w) (T : Finset ℕ) : Quiet s s T := ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

private theorem Quiet.assign {w} {s d : Config w} {T : Finset ℕ} (q : Quiet s d T) (a : ℕ) (ha : a∈T) (x : BitVec w) :
    Quiet s (d.assign a x) T := by
  refine ⟨?_,q.input,q.output,q.coins⟩
  intro i hi
  simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact hi ha : i≠a)] using q.mem i hi

private theorem Quiet.jump {w} {s d : Config w} {T : Finset ℕ} (q : Quiet s d T) (pc : ℕ) : Quiet s {d with pc:=pc} T :=
  ⟨q.mem,q.input,q.output,q.coins⟩

private theorem flagSelf {w} (x : BitVec w) : x/x=if x=0 then 0 else 1 := by
  by_cases hx : x=0
  · simp [hx]
  · have h : (x == 0#w)=false := beq_eq_false_iff_ne.mpr hx
    rw [if_neg hx,BitVec.udiv_self,h]; rfl

private inductive Route | insert | delete | empty | overwrite

private def route {w} (old value : BitVec w) : Route :=
  if old=0 then (if value=0 then .empty else .insert) else (if value=0 then .delete else .overwrite)

private def routeTicks : Route → ℕ | .insert => 5 | .delete => 7 | .empty | .overwrite => 9
private def routePC (e g d x : ℕ) : Route → ℕ | .insert => g | .delete => d | .empty => x | .overwrite => e+9

private structure Gate {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (t out : ℕ) : Prop where
  pc : (run P ω s t).pc=out
  all : ∀ j≤t, Quiet s (run P ω s j) gateTemps
  safe : ∀ j<t, ¬IsCompleted P (run P ω s j)

private theorem gateData {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (e g d x t out : ℕ)
    (link : PackedCodeAt P e (bankOccupancyDispatch g d x)) (le : t≤9) (last : (run P ω s t).pc=out)
    (fr : ∀ j≤t, Quiet s (run P ω s j) gateTemps) (pcs : ∀ j<t,(run P ω s j).pc=e+j) : Gate P ω s t out := by
  refine ⟨last,fr,?_⟩
  rintro j hj ⟨⟨a,look⟩,_⟩
  rw [pcs j hj,link j (by change j<9; omega)] at look
  have hm := List.mem_of_getElem? look
  simp [bankOccupancyDispatch] at hm

set_option maxHeartbeats 1500000 in
private theorem executeGate {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (e g d x : ℕ)
    (wide : 1<w) (pc : s.pc=e) (link : PackedCodeAt P e (bankOccupancyDispatch g d x)) :
    let whereTo := route (s.mem 20) (s.mem 10)
    Gate P ω s (routeTicks whereTo) (routePC e g d x whereTo) := by
  let old := s.mem 20
  let value := s.mem 10
  let o := old/old
  let v := value/value
  have f0 := Quiet.self s gateTemps
  have p0 : (run P ω s 0).pc=e+0 := pc
  have sign0 : (0 : BitVec w).msb=false := BitVec.msb_zero
  have sign1 : (1 : BitVec w).msb=false := by
    have n : (1 : BitVec w).toNat=1 := BitVec.toNat_one (by omega : 0<w)
    rw [BitVec.msb_eq_decide,n]
    rw [decide_eq_false_iff_not]
    exact not_le.mpr (Nat.one_lt_two_pow (by omega : w-1≠0))
  have neg : ((0:BitVec w)-1).msb=true := by
    have sub : (0:BitVec w)-1=BitVec.allOnes w := (BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes
    rw [sub,BitVec.msb_allOnes (by omega : 0<w)]
  have selfSub (y : BitVec w) : y-y=0 := BitVec.sub_self y
  have subZero (y : BitVec w) : y-0=y := BitVec.sub_zero y
  have i0 : P[e]?=some (.one 0) := by simpa [bankOccupancyDispatch] using link 0 (by change 0<9; decide)
  have i1 : P[e+1]?=some (.udiv 12 20 20) := by simpa [bankOccupancyDispatch] using link 1 (by change 1<9; decide)
  have i2 : P[e+2]?=some (.udiv 14 10 10) := by simpa [bankOccupancyDispatch] using link 2 (by change 2<9; decide)
  have i3 : P[e+3]?=some (.sub 16 12 14) := by simpa [bankOccupancyDispatch] using link 3 (by change 3<9; decide)
  have i4 : P[e+4]?=some (.bltz 16 g) := by simpa [bankOccupancyDispatch] using link 4 (by change 4<9; decide)
  have i5 : P[e+5]?=some (.sub 16 14 12) := by simpa [bankOccupancyDispatch] using link 5 (by change 5<9; decide)
  have i6 : P[e+6]?=some (.bltz 16 d) := by simpa [bankOccupancyDispatch] using link 6 (by change 6<9; decide)
  have i7 : P[e+7]?=some (.sub 16 12 0) := by simpa [bankOccupancyDispatch] using link 7 (by change 7<9; decide)
  have i8 : P[e+8]?=some (.bltz 16 x) := by simpa [bankOccupancyDispatch] using link 8 (by change 8<9; decide)
  let s1 := s.assign 0 (1)
  have f1 : Quiet s s1 gateTemps := f0.assign 0 (by simp [gateTemps]) _
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,i0,s1]
  let s2 := s1.assign 12 (o)
  have f2 : Quiet s s2 gateTemps := f1.assign 12 (by simp [gateTemps]) _
  have p2 : s2.pc=e+2 := by simp [s2,s1,Config.assign,pc,Nat.add_assoc]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]
    have h : s1.mem 20=s.mem 20 := f1.mem _ (by simp [gateTemps])
    simp only [step,p1,i1,h,s2]
    rfl
  let s3 := s2.assign 14 (v)
  have f3 : Quiet s s3 gateTemps := f2.assign 14 (by simp [gateTemps]) _
  have p3 : s3.pc=e+3 := by simp [s3,s2,s1,Config.assign,pc,Nat.add_assoc]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]
    have h : s2.mem 10=s.mem 10 := f2.mem _ (by simp [gateTemps])
    simp only [step,p2,i2,h,s3]
    rfl
  let s4 := s3.assign 16 (o-v)
  have f4 : Quiet s s4 gateTemps := f3.assign 16 (by simp [gateTemps]) _
  have p4 : s4.pc=e+4 := by simp [s4,s3,s2,s1,Config.assign,pc,Nat.add_assoc]
  have r4 : run P ω s 4=s4 := by
    rw [next s 3,r3]
    have a : s3.mem 12=o := by simp [s3,s2,Config.assign]
    have b : s3.mem 14=v := by simp [s3,Config.assign]
    simp only [step,p3,i3,a,b,s4]
  have oFlag : o=if old=0 then 0 else 1 := flagSelf old
  have vFlag : v=if value=0 then 0 else 1 := flagSelf value
  let N := route old value
  change Gate P ω s (routeTicks N) (routePC e g d x N)
  by_cases ho : old=0 <;> by_cases hv : value=0
  · have rn : N=.empty := by unfold N route; rw [if_pos ho,if_pos hv]
    rw [rn]; change Gate P ω s 9 (x)
    have oEq : o=0 := oFlag.trans (if_pos ho)
    have vEq : v=0 := vFlag.trans (if_pos hv)
    let s5 := {s4 with pc:=(e+5)}
    have f5 : Quiet s s5 gateTemps := f4.jump _
    have p5 : s5.pc=e+5 := rfl
    have r5 : run P ω s 5=s5 := by
      rw [next s 4,r4]
      have vv : s4.mem 16=o-v := by simp [s4,Config.assign]
      have sign : (s4.mem 16).msb=false := by rw [vv,oEq,vEq,selfSub,sign0]
      simp [step,p4,i4,sign,s5,Nat.add_assoc]
    let s6 := s5.assign 16 (v-o)
    have f6 : Quiet s s6 gateTemps := f5.assign 16 (by simp [gateTemps]) _
    have p6 : s6.pc=e+6 := by simp [s6,Config.assign,p5,Nat.add_assoc]
    have r6 : run P ω s 6=s6 := by
      rw [next s 5,r5]
      have a14 : s5.mem 14=v := by simp [s5,s4,s3,Config.assign]
      have a12 : s5.mem 12=o := by simp [s5,s4,s3,s2,Config.assign]
      simp only [step,p5,i5,a14,a12,s6]
    let s7 := {s6 with pc:=(e+7)}
    have f7 : Quiet s s7 gateTemps := f6.jump _
    have p7 : s7.pc=e+7 := rfl
    have r7 : run P ω s 7=s7 := by
      rw [next s 6,r6]
      have vv : s6.mem 16=v-o := by simp [s6,Config.assign]
      have sign : (s6.mem 16).msb=false := by rw [vv,oEq,vEq,selfSub,sign0]
      simp [step,p6,i6,sign,s7,Nat.add_assoc]
    let s8 := s7.assign 16 (o-1)
    have f8 : Quiet s s8 gateTemps := f7.assign 16 (by simp [gateTemps]) _
    have p8 : s8.pc=e+8 := by simp [s8,Config.assign,p7,Nat.add_assoc]
    have r8 : run P ω s 8=s8 := by
      rw [next s 7,r7]
      have a12 : s7.mem 12=o := by simp [s7,s6,s5,s4,s3,s2,Config.assign]
      have a0 : s7.mem 0=1 := by simp [s7,s6,s5,s4,s3,s2,s1,Config.assign]
      simp only [step,p7,i7,a12,a0,s8]
    let s9 := {s8 with pc:=(x)}
    have f9 : Quiet s s9 gateTemps := f8.jump _
    have p9 : s9.pc=x := rfl
    have r9 : run P ω s 9=s9 := by
      rw [next s 8,r8]
      have vv : s8.mem 16=o-1 := by simp [s8,Config.assign]
      have sign : (s8.mem 16).msb=true := by rw [vv,oEq,neg]
      simp [step,p8,i8,sign,s9]
    apply gateData P ω s e g d x 9 _ link (by decide) (by rw [r9,p9])
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4,r5,r6,r7,r8,r9]) <;> assumption
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4,r5,r6,r7,r8]) <;> assumption
  · have rn : N=.insert := by unfold N route; rw [if_pos ho,if_neg hv]
    rw [rn]; change Gate P ω s 5 (g)
    have oEq : o=0 := oFlag.trans (if_pos ho)
    have vEq : v=1 := vFlag.trans (if_neg hv)
    let s5 := {s4 with pc:=(g)}
    have f5 : Quiet s s5 gateTemps := f4.jump _
    have p5 : s5.pc=g := rfl
    have r5 : run P ω s 5=s5 := by
      rw [next s 4,r4]
      have vv : s4.mem 16=o-v := by simp [s4,Config.assign]
      have sign : (s4.mem 16).msb=true := by rw [vv,oEq,vEq,neg]
      simp [step,p4,i4,sign,s5]
    apply gateData P ω s e g d x 5 _ link (by decide) (by rw [r5,p5])
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4,r5]) <;> assumption
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4]) <;> assumption
  · have rn : N=.delete := by unfold N route; rw [if_neg ho,if_pos hv]
    rw [rn]; change Gate P ω s 7 (d)
    have oEq : o=1 := oFlag.trans (if_neg ho)
    have vEq : v=0 := vFlag.trans (if_pos hv)
    let s5 := {s4 with pc:=(e+5)}
    have f5 : Quiet s s5 gateTemps := f4.jump _
    have p5 : s5.pc=e+5 := rfl
    have r5 : run P ω s 5=s5 := by
      rw [next s 4,r4]
      have vv : s4.mem 16=o-v := by simp [s4,Config.assign]
      have sign : (s4.mem 16).msb=false := by rw [vv,oEq,vEq,subZero,sign1]
      simp [step,p4,i4,sign,s5,Nat.add_assoc]
    let s6 := s5.assign 16 (v-o)
    have f6 : Quiet s s6 gateTemps := f5.assign 16 (by simp [gateTemps]) _
    have p6 : s6.pc=e+6 := by simp [s6,Config.assign,p5,Nat.add_assoc]
    have r6 : run P ω s 6=s6 := by
      rw [next s 5,r5]
      have a14 : s5.mem 14=v := by simp [s5,s4,s3,Config.assign]
      have a12 : s5.mem 12=o := by simp [s5,s4,s3,s2,Config.assign]
      simp only [step,p5,i5,a14,a12,s6]
    let s7 := {s6 with pc:=(d)}
    have f7 : Quiet s s7 gateTemps := f6.jump _
    have p7 : s7.pc=d := rfl
    have r7 : run P ω s 7=s7 := by
      rw [next s 6,r6]
      have vv : s6.mem 16=v-o := by simp [s6,Config.assign]
      have sign : (s6.mem 16).msb=true := by rw [vv,oEq,vEq,neg]
      simp [step,p6,i6,sign,s7]
    apply gateData P ω s e g d x 7 _ link (by decide) (by rw [r7,p7])
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4,r5,r6,r7]) <;> assumption
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4,r5,r6]) <;> assumption
  · have rn : N=.overwrite := by unfold N route; rw [if_neg ho,if_neg hv]
    rw [rn]; change Gate P ω s 9 (e+9)
    have oEq : o=1 := oFlag.trans (if_neg ho)
    have vEq : v=1 := vFlag.trans (if_neg hv)
    let s5 := {s4 with pc:=(e+5)}
    have f5 : Quiet s s5 gateTemps := f4.jump _
    have p5 : s5.pc=e+5 := rfl
    have r5 : run P ω s 5=s5 := by
      rw [next s 4,r4]
      have vv : s4.mem 16=o-v := by simp [s4,Config.assign]
      have sign : (s4.mem 16).msb=false := by rw [vv,oEq,vEq,selfSub,sign0]
      simp [step,p4,i4,sign,s5,Nat.add_assoc]
    let s6 := s5.assign 16 (v-o)
    have f6 : Quiet s s6 gateTemps := f5.assign 16 (by simp [gateTemps]) _
    have p6 : s6.pc=e+6 := by simp [s6,Config.assign,p5,Nat.add_assoc]
    have r6 : run P ω s 6=s6 := by
      rw [next s 5,r5]
      have a14 : s5.mem 14=v := by simp [s5,s4,s3,Config.assign]
      have a12 : s5.mem 12=o := by simp [s5,s4,s3,s2,Config.assign]
      simp only [step,p5,i5,a14,a12,s6]
    let s7 := {s6 with pc:=(e+7)}
    have f7 : Quiet s s7 gateTemps := f6.jump _
    have p7 : s7.pc=e+7 := rfl
    have r7 : run P ω s 7=s7 := by
      rw [next s 6,r6]
      have vv : s6.mem 16=v-o := by simp [s6,Config.assign]
      have sign : (s6.mem 16).msb=false := by rw [vv,oEq,vEq,selfSub,sign0]
      simp [step,p6,i6,sign,s7,Nat.add_assoc]
    let s8 := s7.assign 16 (o-1)
    have f8 : Quiet s s8 gateTemps := f7.assign 16 (by simp [gateTemps]) _
    have p8 : s8.pc=e+8 := by simp [s8,Config.assign,p7,Nat.add_assoc]
    have r8 : run P ω s 8=s8 := by
      rw [next s 7,r7]
      have a12 : s7.mem 12=o := by simp [s7,s6,s5,s4,s3,s2,Config.assign]
      have a0 : s7.mem 0=1 := by simp [s7,s6,s5,s4,s3,s2,s1,Config.assign]
      simp only [step,p7,i7,a12,a0,s8]
    let s9 := {s8 with pc:=(e+9)}
    have f9 : Quiet s s9 gateTemps := f8.jump _
    have p9 : s9.pc=e+9 := rfl
    have r9 : run P ω s 9=s9 := by
      rw [next s 8,r8]
      have vv : s8.mem 16=o-1 := by simp [s8,Config.assign]
      have sign : (s8.mem 16).msb=false := by rw [vv,oEq,selfSub,sign0]
      simp [step,p8,i8,sign,s9,Nat.add_assoc]
    apply gateData P ω s e g d x 9 _ link (by decide) (by rw [r9,p9])
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4,r5,r6,r7,r8,r9]) <;> assumption
    · intro j hj; interval_cases j <;> (try simp only [r1,r2,r3,r4,r5,r6,r7,r8]) <;> assumption

private def work : Finset ℕ := {0,2,4,8,12,14,16,20}
private def A (R B : ℕ) : ℝ := ((sharedBankBase R B+sharedBankStride B+1 : ℕ):ℝ)
private theorem Apos (R B : ℕ) : 0≤A R B := by unfold A; positivity

private theorem coreOutside (i : ℕ) : packedCoreReg i∉work := by simp [work,packedCoreReg]; omega

private theorem workAllowed {R a : ℕ} (h : a ∈ work) : packedWorkingReg R a := by
  simp only [work,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Or.inl ⟨by decide,by decide⟩

private theorem Quiet.enlarge {w} {s d : Config w} {S T : Finset ℕ} (q : Quiet s d S) (h : S⊆T) : Quiet s d T :=
  ⟨fun _ hi => q.mem _ (fun hS => hi (h hS)),q.input,q.output,q.coins⟩

private theorem Quiet.trans {w} {s d y : Config w} {T : Finset ℕ} (q : Quiet s d T) (p : Quiet d y T) : Quiet s y T :=
  ⟨fun i hi => (p.mem i hi).trans (q.mem i hi),p.input.trans q.input,p.output.trans q.output,p.coins.trans q.coins⟩

private theorem frameStorage {w R B} {s d : Config w} {cells : (ℕ × ℕ) →₀ BitVec w}
    (store : SharedBankStorageSpec) (st : SharedBankStorage R B w cells s.mem) (q : Quiet s d work) :
    Nonempty (SharedBankStorage R B w cells d.mem) :=
  store.2.1 R B w _ _ _ ⟨st⟩ (fun _ h => q.mem _ (fun hw => h (workAllowed hw)))

private theorem pointSpace {w R B} {cells : (ℕ × ℕ) →₀ BitVec w} {s : Config w} (store : SharedBankStorageSpec)
    (st : SharedBankStorage R B w cells s.mem) : LeReal (usedCells s) (A R B*(1+cells.support.card)) :=
  (store.2.2 R B w ⟨s,cells⟩ s st).2.1

private structure Lead {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (t : ℕ) : Prop where
  all : ∀ u≤t, Quiet s (run P ω s u) work
  safe : ∀ u<t, ¬IsCompleted P (run P ω s u)

private theorem Lead.join {w t n} {P : Program} {ω : ℕ → BitVec w} (s : Config w)
    (f : Lead P ω s t) (h : Lead P ω (run P ω s t) n) : Lead P ω s (t+n) := by
  have cut {u : ℕ} (hu : t≤u) : run P ω s u=run P ω (run P ω s t) (u-t) := by
    simpa only [show t+(u-t)=u by omega] using forward (P:=P) (ω:=ω) s t (u-t)
  constructor
  · intro u hu
    by_cases earlier : u≤t
    · exact f.all _ earlier
    · rw [cut (by omega)]; exact (f.all _ le_rfl).trans (h.all _ (by omega))
  · intro u hu
    by_cases earlier : u<t
    · exact f.safe _ earlier
    · rw [cut (by omega)]; exact h.safe _ (by omega)

private def prologue (base b : ℕ) : Program := packedLiteral 8 (payloadLane base b) ++ bankFetchBlock 20

private theorem prepare {w R B} (store : SharedBankStorageSpec) (fetch : SparseFetchSpec)
    (P : Program) (ω : ℕ → BitVec w) (s : Config w) (entry b : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w)
    (st : SharedBankStorage R B w cells s.mem) (hb : b<B) (hw : 0<w) (pc : s.pc=entry)
    (laneSmall : payloadLane (sharedBankBase R B) b < 2^w)
    (link : PackedCodeAt P entry (prologue (sharedBankBase R B) b)) :
    let t := (prologue (sharedBankBase R B) b).length
    let d := run P ω s t
    Lead P ω s t ∧ d.pc=entry+t ∧ (d.mem 8).toNat=payloadLane (sharedBankBase R B) b ∧
      d.mem 20=cells (b,(s.mem 6).toNat) := by
  let base := sharedBankBase R B
  let X := packedLiteral 8 (payloadLane base b)
  let t := X.length
  let c := run P ω s t
  have split : PackedCodeAt P entry (X++bankFetchBlock 20) := link
  have sc := leftCode split
  have lead0 : Lead P ω s t := by
    refine ⟨?_,simpleReadNever ω s sc pc (literalWrites 8 _)⟩
    intro u hu
    obtain ⟨_,m,i,o,c⟩ := straight ω s sc pc (literalWrites 8 _) u hu
    exact (show Quiet s _ {0,8} from ⟨m,i,o,c⟩).enlarge (by intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton,work] at ha ⊢; tauto)
  have nextPC : c.pc=entry+t := (straight ω s sc pc (literalWrites 8 _) t le_rfl).1
  have lane : (c.mem 8).toNat=payloadLane base b := by
    rw [show c.mem 8=BitVec.ofNat w (payloadLane base b) from literalWord P ω 8 _ (by decide) s sc pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt laneSmall]
  obtain ⟨mid⟩ := frameStorage store st (lead0.all _ le_rfl)
  have view := (store.2.2 R B w ⟨c,cells⟩ c mid).1
  have guide := fetch P (entry+t) 20 base B b (rightCode split) (by decide) (by decide)
    (by dsimp [base,sharedBankBase]; omega) hb w ω c cells hw nextPC lane view
  obtain ⟨found,trace⟩ := guide
  have info := trace 8 le_rfl
  have lead1 : Lead P ω c 8 := by
    constructor
    · intro u hu
      obtain ⟨_,_,m,i,o,coins,_⟩ := trace u hu
      refine ⟨?_,i,o,coins⟩
      intro a ha
      simp only [work,Finset.mem_insert,Finset.mem_singleton] at ha
      exact m a (by tauto) (by tauto) (by tauto) (by tauto)
    · rintro u hu ⟨⟨a,lookup⟩,_⟩
      rw [(trace u (by omega)).1,rightCode split u (by exact hu)] at lookup
      have hm := List.mem_of_getElem? lookup
      simp [bankFetchBlock] at hm
  have len : (prologue base b).length=t+8 := by simp [prologue,t,X,bankFetchBlock]
  change Lead P ω s (prologue base b).length ∧ (run P ω s (prologue base b).length).pc=entry+(prologue base b).length ∧
    ((run P ω s (prologue base b).length).mem 8).toNat=payloadLane base b ∧ (run P ω s (prologue base b).length).mem 20=cells (b,(s.mem 6).toNat)
  simp only [len,forward]
  refine ⟨lead0.join s lead1,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using info.1
  · rw [info.2.2.1 8 (by decide) (by decide) (by decide) (by decide)]; exact lane
  · rw [found,(lead0.all t le_rfl).mem 6 (by simp [work])]

private theorem gateLead {w t out} {P : Program} {ω : ℕ → BitVec w} {s : Config w} (G : Gate P ω s t out) : Lead P ω s t :=
  ⟨fun u hu => (G.all u hu).enlarge (by intro a ha; simp only [work,gateTemps,Finset.mem_insert,Finset.mem_singleton] at ha ⊢; tauto),G.safe⟩

private theorem leReal_mono {x : ℕ∞} {a b : ℝ} (h : LeReal x a) (le : a≤b) : LeReal x b := by
  obtain ⟨i,hi,hl⟩ := h
  exact ⟨i,hi,hl.trans le⟩

private theorem squareOne (h : ℕ) : (1 : ℝ)≤((h:ℝ)+1)^2 := by
  nlinarith [Nat.cast_nonneg (α:=ℝ) h,sq_nonneg (h:ℝ)]

private theorem localSpace {R B z z' : ℕ} {x : ℕ∞} {D : ℝ}
    (h : LeReal x (A R B*(1+z))) (big : A R B≤D) : LeReal x (D*(1+max z z')) :=
  leReal_mono h (mul_le_mul big (by norm_cast; omega) (by positivity) ((Apos R B).trans big))

private theorem withPrefix {w R B t} (store : SharedBankStorageSpec) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (D C : ℝ) (done : ℕ) (cells after : (ℕ × ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (pre : Lead P ω s t) (ha : A R B≤D) (_hc : 0≤C) (hmax : t+C≤D)
    (h : bankWriteResult R B C P ω (run P ω s t) done cells after) : bankWriteResult R B D P ω s done cells after := by
  let d := run P ω s t
  let z := cells.support.card
  let z' := after.support.card
  have cut {u : ℕ} (hu : t≤u) : run P ω s u=run P ω d (u-t) := by
    simpa only [show t+(u-t)=u by omega] using forward (P:=P) (ω:=ω) s t (u-t)
  rcases h with ⟨trap,bad⟩|⟨r,rpos,p,final,regs,i,o,coins,safe,cost⟩
  · refine Or.inl ⟨?_,bad⟩
    intro u; by_cases earlier : u<t
    · exact pre.safe u earlier
    · rw [cut (by omega)]; exact trap _
  · have q := pre.all t le_rfl
    refine Or.inr ⟨t+r,by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [forward]; exact p
    · rw [forward]; exact final
    · rw [forward]; exact fun a ha => (regs a ha).trans (q.mem _ (coreOutside a))
    · rw [forward]; exact i.trans q.input
    · rw [forward]; exact o.trans q.output
    · rw [forward]; exact coins.trans q.coins
    · intro u hu; by_cases earlier : u<t
      · exact pre.safe _ earlier
      · rw [cut (by omega)]; exact safe _ (by omega)
    · intro cap
      obtain ⟨ht,hs⟩ := cost cap
      let Q : ℝ := ((Nat.clog 2 (max z z'+2):ℝ)+1)^2
      have qq : 1≤Q := squareOne _
      have tt : (r:ℝ)≤C*Q := ht
      refine ⟨?_,?_⟩
      · change ((t+r:ℕ):ℝ)≤D*Q
        push_cast
        calc
          _ ≤ (t:ℝ)*Q+C*Q := add_le_add (le_mul_of_one_le_right (by positivity) qq) tt
          _ = ((t:ℝ)+C)*Q := (add_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hmax (by linarith)
      · intro u hu; by_cases earlier : u≤t
        · obtain ⟨su⟩ := frameStorage store st (pre.all u earlier)
          exact localSpace (pointSpace store su) ha
        · rw [cut (by omega)]
          exact leReal_mono (hs (u-t) (by omega)) (mul_le_mul_of_nonneg_right (by have := Nat.cast_nonneg (α:=ℝ) t; linarith) (by positivity))

private theorem sameResult {w R B t} (store : SharedBankStorageSpec) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (D : ℝ) (done : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (pre : Lead P ω s t) (ht : 0<t) (small : (t : ℝ)≤D) (ha : A R B≤D) (pc : (run P ω s t).pc=done) :
    bankWriteResult R B D P ω s done cells cells := by
  have q := pre.all t le_rfl
  refine Or.inr ⟨t,ht,pc,frameStorage store st q,fun i _ => q.mem _ (coreOutside i),q.input,q.output,q.coins,pre.safe,?_⟩
  intro _
  refine ⟨small.trans (le_mul_of_one_le_right ((Apos R B).trans ha) (squareOne _)),?_⟩
  intro i hi; obtain ⟨su⟩ := frameStorage store st (pre.all i hi)
  exact localSpace (pointSpace store su) ha

private theorem offsetCells {x y : ℕ∞} {a : ℝ} (h : LeReal x a) (small : y≤x+4) : LeReal y (a+4) := by
  obtain ⟨n,hn,na⟩ := h
  have yn : y≤((n+4:ℕ):ℕ∞) := by simpa only [hn,Nat.cast_add,Nat.cast_ofNat] using small
  lift y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) yn
  have le : y≤n+4 := by exact_mod_cast yn
  refine ⟨y,rfl,?_⟩
  have real : (y:ℝ)≤(n:ℝ)+4 := by exact_mod_cast le
  linarith

private theorem presentWrite {w R B b entry done} (store : SharedBankStorageSpec) (ov : SharedBankOverwriteSpec)
    (P : Program) (ω : ℕ → BitVec w) (s : Config w) (cells : (ℕ × ℕ) →₀ BitVec w) (D : ℝ)
    (st : SharedBankStorage R B w cells s.mem) (hw : 0<w) (hb : b<B) (ep : s.pc=entry)
    (lane : (s.mem 8).toNat=payloadLane (sharedBankBase R B) b) (old : cells (b,(s.mem 6).toNat)≠0) (v : s.mem 10≠0)
    (link : PackedCodeAt P entry (bankPayloadPutBlock++[.jmp done])) (timeBig : 9≤D) (big : A R B+4≤D) :
    bankWriteResult R B D P ω s done cells (cells.update (b,(s.mem 6).toNat) (s.mem 10)) := by
  let base := sharedBankBase R B
  let k := (s.mem 6).toNat
  let addr := payloadAddress s.mem base b k
  let newCells := cells.update (b,k) (s.mem 10)
  let c := run P ω s 8
  let last := {c with pc:=done}
  obtain ⟨pc,_,⟨st',_,_⟩,fr,all⟩ := ov P entry R B b hb (leftCode link) w ω ⟨s,cells⟩ s st hw ep lane old v
  have jump : P[c.pc]?=some (.jmp done) := by rw [pc]; simpa [bankPayloadPutBlock] using rightCode link 0 (by simp)
  have finish : run P ω s 9=last := by rw [next s 8]; change step P ω c=_; simp only [step,jump,last]
  have disk : 2*base≤addr := by dsimp [addr,payloadAddress,payloadLane]; omega
  have smallCore (i : ℕ) (hi : i<R) : packedCoreReg i<2*base := by dsimp [packedCoreReg,base,sharedBankBase]; omega
  have realA := Apos R B
  refine Or.inr ⟨9,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [finish]
  · rw [finish]; exact ⟨st'⟩
  · rw [finish]; intro i hi
    have bound := smallCore i hi
    exact fr _ (by dsimp [packedCoreReg]; omega) (by dsimp [packedCoreReg]; omega) (by dsimp [packedCoreReg]; omega) (by change packedCoreReg i≠addr; omega)
  · rw [finish]; exact (all 8 le_rfl).2.1
  · rw [finish]; exact (all 8 le_rfl).2.2.1
  · rw [finish]; exact (all 8 le_rfl).2.2.2.1
  · intro j hj; rintro ⟨⟨a,lookup⟩,_⟩
    by_cases earlier : j<8
    · rw [(all j (by omega)).1,leftCode link j earlier] at lookup
      have hm := List.mem_of_getElem? lookup
      simp [bankPayloadPutBlock] at hm
    · have eq : j=8 := by omega
      subst j; rw [jump] at lookup; cases lookup
  · intro _
    refine ⟨timeBig.trans (le_mul_of_one_le_right (by linarith) (squareOne _)),?_⟩
    intro j hj
    have bound : usedCells (run P ω s j) ≤ usedCells s+4 := by
      by_cases earlier : j≤8
      · exact (all j earlier).2.2.2.2
      · have eq : j=9 := by omega
        subst j; rw [finish]; exact (all 8 le_rfl).2.2.2.2
    have lin := offsetCells (pointSpace store st) bound
    apply leReal_mono lin
    let z := cells.support.card
    let z' := newCells.support.card
    change A R B*(1+(z:ℝ))+4≤D*(1+((max z z':ℕ):ℝ))
    have ge : (z:ℝ)≤((max z z':ℕ):ℝ) := by exact_mod_cast le_max_left z z'
    have dz := Nat.cast_nonneg (α:=ℝ) z
    calc
      _ ≤ (A R B+4)*(1+(z:ℝ)) := by nlinarith
      _ ≤ _ := mul_le_mul big (by linarith) (by positivity) (by linarith)

private def setupMax (R B : ℕ) : ℕ := (Finset.range B).sup (fun b => (prologue (sharedBankBase R B) b).length)
private def block {R B} (F : ChangingBankWrites R B) (b start done : ℕ) : Program :=
  let pre := prologue (sharedBankBase R B) b
  let e := start+pre.length
  let g := e+18
  let fresh := F.code true b g done
  let d := g+fresh.length
  pre ++ (bankOccupancyDispatch g d done ++ ((bankPayloadPutBlock++[Instr.jmp done]) ++ (fresh++F.code false b d done)))

private def C {R B} (F : ChangingBankWrites R B) : ℝ := ((setupMax R B+50 : ℕ):ℝ)+A R B+F.C

private theorem maxIs {R B b} (hb : b<B) : (prologue (sharedBankBase R B) b).length ≤ setupMax R B :=
  Finset.le_sup (f:=fun i => (prologue (sharedBankBase R B) i).length) (Finset.mem_range.mpr hb)

private theorem sizes {R B} (F : ChangingBankWrites R B) (b start done : ℕ) (hb : b<B) :
    (block F b start done).length ≤ setupMax R B+18+2*F.span := by
  let p := prologue (sharedBankBase R B) b
  let g := start+p.length+18
  let G := F.code true b g done
  have h1 : G.length≤F.span := F.bound true b hb g done
  have h2 := F.bound false b hb (g+G.length) done
  have hp : p.length ≤ setupMax R B := maxIs hb
  change (p++(bankOccupancyDispatch g (g+G.length) done++((bankPayloadPutBlock++[Instr.jmp done])++(G++F.code false b (g+G.length) done)))).length≤_
  simp only [List.length_append,show (bankOccupancyDispatch g (g+G.length) done).length=9 from rfl,show bankPayloadPutBlock.length=8 from rfl,List.length_singleton]
  omega

private theorem execute {w R B} (store : SharedBankStorageSpec) (fetch : SparseFetchSpec) (ov : SharedBankOverwriteSpec)
    (F : ChangingBankWrites R B) (P : Program) (ω : ℕ → BitVec w) (s : Config w) (start done b : ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem) (hb : b<B) (hw : 1<w)
    (wf : F.w₀≤w) (ls : payloadLane (sharedBankBase R B) b<2^w) (spc : s.pc=start)
    (link : PackedCodeAt P start (block F b start done)) :
    bankWriteResult R B (C F) P ω s done cells (cells.update (b,(s.mem 6).toNat) (s.mem 10)) := by
  let base := sharedBankBase R B
  let X := prologue base b
  let e := start+X.length
  let g := e+18
  let G := F.code true b g done
  let d := g+G.length
  let D := F.code false b d done
  let check := bankOccupancyDispatch g d done
  let steady := bankPayloadPutBlock++[Instr.jmp done]
  have split : PackedCodeAt P start (X++(check++(steady++(G++D)))) := link
  have blocks := rightCode split
  have guard : PackedCodeAt P e check := leftCode blocks
  have tails := rightCode blocks
  have wc : PackedCodeAt P (e+9) steady := leftCode tails
  have storageTail : PackedCodeAt P g (G++D) := by
    change PackedCodeAt P (e+18) (G++D)
    exact rightCode tails
  have gc : PackedCodeAt P g G := leftCode storageTail
  have dc : PackedCodeAt P d D := rightCode storageTail
  let mid := run P ω s X.length
  obtain ⟨entryLead,midPc,midLane,midOld⟩ := prepare store fetch P ω s start b cells st hb (by omega) spc ls (leftCode split)
  change Lead P ω s X.length at entryLead
  change mid.pc=e at midPc
  change (mid.mem 8).toNat=payloadLane base b at midLane
  change mid.mem 20=cells (b,(s.mem 6).toNat) at midOld
  let key := (s.mem 6).toNat
  let v := s.mem 10
  let old := cells (b,key)
  let r := route (mid.mem 20) (mid.mem 10)
  let n := routeTicks r
  let t := X.length+n
  let y := run P ω s t
  have timeN : 0<n ∧ n≤9 := by cases h : r <;> simp [n,h,routeTicks]
  have midValue : mid.mem 10=v := (entryLead.all _ le_rfl).mem _ (by simp [work])
  have loc : r=route old v := by rw [show r=route (mid.mem 20) (mid.mem 10) from rfl,midOld,midValue]
  have trace : Gate P ω mid n (routePC e g d done r) := executeGate P ω mid e g d done hw midPc guard
  have lead : Lead P ω s t := entryLead.join s (gateLead trace)
  have move : y=run P ω mid n := forward s X.length n
  have ypc : y.pc=routePC e g d done r := move ▸ trace.pc
  have lane : (y.mem 8).toNat=payloadLane base b := by rw [move,(trace.all n le_rfl).mem 8 (by simp [gateTemps])]; exact midLane
  have oldValue : y.mem 20=old := by rw [move,(trace.all n le_rfl).mem 20 (by simp [gateTemps])]; exact midOld
  have yy := lead.all t le_rfl
  have yKey : (y.mem 6).toNat=key := congrArg BitVec.toNat (yy.mem 6 (by simp [work]))
  have yValue : y.mem 10=v := yy.mem 10 (by simp [work])
  obtain ⟨reached⟩ := frameStorage store st yy
  have prefixSize : X.length ≤ setupMax R B := maxIs hb
  have cost : (t:ℝ)≤(setupMax R B:ℝ)+9 := by
    have bound : t ≤ setupMax R B+9 := by dsimp [t]; omega
    exact_mod_cast bound
  have oldC := F.positive
  have ac := Apos R B
  have setupPos := Nat.cast_nonneg (α:=ℝ) (setupMax R B)
  have cf : C F=(setupMax R B:ℝ)+50+A R B+F.C := by simp [C]
  have factor : A R B≤C F := by rw [cf]; linarith
  have growSmall : (t:ℝ)+F.C≤C F := by rw [cf]; linarith
  have changing (direction : Bool) (atPC : ℕ) (position : y.pc=atPC)
      (code : PackedCodeAt P atPC (F.code direction b atPC done))
      (mode : if direction then old=0 ∧ v≠0 else old≠0 ∧ v=0) :
      bankWriteResult R B (C F) P ω s done cells (cells.update (b,key) v) := by
    have raw := F.execute direction b hb P atPC done w ω y cells wf hw position reached code lane
    dsimp only at raw
    rw [yKey,yValue] at raw
    exact withPrefix store P ω s (C F) F.C done cells _ st lead factor oldC growSmall (raw oldValue mode)
  by_cases was : old=0 <;> by_cases becomes : v=0
  · have rr : r=.empty := by rw [loc,route,if_pos was,if_pos becomes]
    have endPC : y.pc=done := by simpa only [rr,routePC] using ypc
    have same : cells.update (b,key) v=cells := by
      apply Finsupp.ext; intro a; by_cases eq : a=(b,key)
      · subst a; simpa only [Finsupp.update_apply,if_pos rfl,ite_true] using becomes.trans was.symm
      · simp only [Finsupp.update_apply,if_neg eq]
    change bankWriteResult R B (C F) P ω s done cells (cells.update (b,key) v)
    rw [same]
    apply sameResult store P ω s (C F) done cells st lead (by dsimp [t]; omega) _ factor endPC
    rw [cf]; linarith
  · have rr : r=.insert := by rw [loc,route,if_pos was,if_neg becomes]
    exact changing true g (by simpa only [rr,routePC] using ypc) gc ⟨was,becomes⟩
  · have rr : r=.delete := by rw [loc,route,if_neg was,if_pos becomes]
    exact changing false d (by simpa only [rr,routePC] using ypc) dc ⟨was,becomes⟩
  · have rr : r=.overwrite := by rw [loc,route,if_neg was,if_neg becomes]
    have endPC : y.pc=e+9 := by simpa only [rr,routePC] using ypc
    let J := A R B+20
    have jot : 9≤J := by dsimp [J]; linarith
    have big : A R B+4≤J := by dsimp [J]; linarith
    have stable := presentWrite store ov P ω y cells J reached (by omega) hb endPC lane (by rwa [yKey]) (by rwa [yValue]) wc jot big
    rw [yKey,yValue] at stable
    exact withPrefix store P ω s (C F) J done cells _ st lead factor (by dsimp [J]; linarith) (by dsimp [J]; rw [cf]; linarith) stable

theorem solution (hfetch : SparseFetchSpec) (hstorage : SharedBankStorageSpec) (hover : SharedBankOverwriteSpec)
    (R B : ℕ) (F : ChangingBankWrites R B) : Nonempty (SharedWriteKernel R B) := by
  let maxWidth := F.w₀ + payloadLane (sharedBankBase R B) B + 3
  refine ⟨{
    code := block F
    span := setupMax R B+18+2*F.span
    w₀ := maxWidth
    C := C F
    positive := ?_
    bound := fun b hb start done => sizes F b start done hb
    execute := ?_ }⟩
  · have h := F.positive; have a := Apos R B; unfold C; positivity
  · intro b hb P start done w ω s cells hw pc st link
    have wide : 1<w := by dsimp [maxWidth] at hw; omega
    have wF : F.w₀≤w := by dsimp [maxWidth] at hw; omega
    have small : payloadLane (sharedBankBase R B) b < 2^w := by
      have := Nat.lt_two_pow_self (n:=w)
      dsimp [maxWidth,payloadLane] at hw ⊢; omega
    exact execute hstorage hfetch hover F P ω s start done b cells st hb wide wF small pc link
