-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_bootstrap
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:33:49.973633+00:00
-- url     : https://prove2.me/submissions/fb9b11ea-3558-47d1-b3bb-2c8f795ab223

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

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


private theorem branchAt {w i ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.bltz i label))) (v : Bool)
    (hv : (c.cpu.mem i).msb=v) : bankStep L ω c = go c (if v then label else ep+1) := by
  cases v <;> simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go,hv]

private theorem jumpAt {w ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.jmp label))) : bankStep L ω c = go c label := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b<2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a<b) := by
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
    by_cases h : a<b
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


private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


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

private abbrev File (w:ℕ) := ℕ→BitVec w

private def plain : BankInstr→Bool
  | .core (.one _) | .core (.add _ _ _) | .core (.sub _ _ _) | .core (.udiv _ _ _)
  | .core (.shl _ _ _) | .core (.shr _ _ _) =>true
  | _=>false
private def eval {w : ℕ} (f:File w) : BankInstr→File w
  | .core (.one d)=>Function.update f d 1
  | .core (.add d x y)=>Function.update f d (f x+f y)
  | .core (.sub d x y)=>Function.update f d (f x-f y)
  | .core (.udiv d x y)=>Function.update f d (f x/f y)
  | .core (.shl d x y)=>Function.update f d (f x <<< (f y).toNat)
  | .core (.shr d x y)=>Function.update f d (f x >>> (f y).toNat)
  | _=>f
private def evalList {w : ℕ} (f:File w) (xs:BankProgram) := xs.foldl eval f
private theorem evalAppend {w : ℕ} (f : File w) (xs ys : BankProgram) :
    evalList f (xs++ys)=evalList (evalList f xs) ys :=List.foldl_append
private def Linked (L : BankProgram) (entry : ℕ) (frag : BankProgram) := ∀ j<frag.length,L[entry+j]?=frag[j]?
private theorem prefixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L e x := by
  intro i hi;exact (h i (by simp;omega)).trans (List.getElem?_append_left hi)
private theorem suffixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L (e+x.length) y := by
  intro i hi
  have t:=h (x.length+i) (by simp;omega)
  rw [List.getElem?_append_right (by omega)] at t
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using t

private theorem plainEval {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (op : BankInstr)
    (pc:L[c.cpu.pc]?=some op) (valid:plain op=true) :
    let d:=bankStep L ω c;d.cpu.pc=c.cpu.pc+1 ∧ d.cpu.mem=eval c.cpu.mem op ∧ d.cells=c.cells ∧
    d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos := by
  cases op with
  | core ins=>cases ins <;> simp [plain] at valid <;>
      simp [bankStep,step,pc,List.getElem?_map,BankInstr.coreOpcode,eval,Config.assign]
  | _=>simp [plain] at valid

private theorem straight {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops:BankProgram) (e : ℕ) (c : BankConfig w)
    (pc:c.cpu.pc=e) (link:Linked L e ops) (valid:∀op∈ops,plain op=true) :
    let d:=bankRun L ω c ops.length;d.cpu.pc=e+ops.length ∧ d.cpu.mem=evalList c.cpu.mem ops ∧
    d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
    ∀ j ≤ ops.length,(bankRun L ω c j).cells=c.cells := by
  induction ops generalizing e c with
  | nil=>simp [bankRun,evalList,pc]
  | cons i rest ih=>
    let d:=bankStep L ω c
    have first:L[c.cpu.pc]?=some i:=pc▸link 0 (by simp)
    obtain ⟨toPC,mem,toCells,inp,outp,coins⟩:=plainEval L ω c i first (valid i (by simp))
    have linked : Linked L (e+1) rest:=by
      intro j hj;have t:=link (j+1) (by simp;omega)
      simpa only [List.getElem?_cons_succ,show e+(j+1)=e+1+j by omega] using t
    obtain ⟨endPC,me,ins,outs,cs,trace⟩:=ih (e+1) d (toPC.trans (congrArg (·+1) pc)) linked (fun x hx=>valid x (by simp [hx]))
    have right (j : ℕ) : bankRun L ω c (j+1)=bankRun L ω d j := Function.iterate_succ_apply _ _ _
    dsimp only [List.length_cons];rw [right]
    refine ⟨endPC.trans (by omega),?_,ins.trans inp,outs.trans outp,cs.trans coins,?_⟩
    · change (bankRun L ω d rest.length).cpu.mem=evalList (eval c.cpu.mem i) rest
      exact me.trans (congrArg (fun f:File w=>evalList f rest) mem)
    · intro j hj;cases j with
      | zero=>rfl
      | succ j=>rw [right];exact (trace j (by omega)).trans toCells

private def digit (dst b : ℕ) : BankProgram :=
  [.core (.add dst dst dst)]++(if b=0 then [] else [inc dst])
private theorem digitPlain (d b : ℕ) : ∀ i∈digit d b,plain i=true := by
  intro i hi
  by_cases hb:b=0
  · simp [digit,hb] at hi;subst i;rfl
  · simp [digit,hb] at hi;rcases hi with rfl|rfl <;> rfl
private theorem loadPlain (d n : ℕ) : ∀i∈loadNat d n,plain i=true := by
  intro i hi
  change i∈clear d::(Nat.digits 2 n).reverse.flatMap (digit d) at hi
  rcases List.mem_cons.mp hi with rfl|hi
  · rfl
  · obtain ⟨b,_,h⟩:=List.mem_flatMap.mp hi;exact digitPlain d b i h
private theorem markPlain (base n : ℕ) : ∀i∈mark base n,plain i=true := by
  intro i hi;obtain ⟨k,_,rfl⟩:=List.mem_map.mp hi;split <;> rfl

private theorem digitsFile {w : ℕ} (file : File w) (dst : ℕ) (bits:List ℕ)
    (hOne:file Reg.one=1) (hZero:file dst=0) (sep:dst ≠ Reg.one) (bounded:∀b∈bits,b<2) :
    evalList file (bits.reverse.flatMap (digit dst))=Function.update file dst (BitVec.ofNat w (Nat.ofDigits 2 bits)) := by
  induction bits with
  | nil=>funext i;by_cases h:i=dst <;> simp [evalList,h,hZero,Function.update]
  | cons b bs ih=>
    have bound:b<2:=bounded b (by simp)
    have rest:=ih (fun x hx=>bounded x (by simp [hx]))
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,evalAppend,rest]
    have oneOther:Reg.one ≠ dst:=Ne.symm sep
    interval_cases b <;> funext i <;> by_cases he:i=dst <;>
      simp [he,digit,evalList,eval,inc,Function.update,oneOther,hOne,Nat.ofDigits_cons,BitVec.ofNat_add,
        BitVec.ofNat_mul,Nat.two_mul,two_mul,add_comm,add_assoc]

private theorem constantFile {w : ℕ} (file : File w) (dst value : ℕ) (hOne:file Reg.one=1)
    (hZero:file Reg.zero=0) (sep:dst ≠ Reg.one) :
    evalList file (loadNat dst value)=Function.update file dst (BitVec.ofNat w value) := by
  let cleared:=Function.update file dst (0:BitVec w)
  change evalList (eval file (clear dst)) ((Nat.digits 2 value).reverse.flatMap (digit dst))=_
  have eq:eval file (clear dst)=cleared:=by simp [clear,copy,eval,cleared,hZero]
  rw [eq,digitsFile cleared dst (Nat.digits 2 value) (by simp [cleared,Ne.symm sep,hOne]) (by simp [cleared]) sep (fun _ hx=>Nat.digits_lt_base (by decide) hx),Nat.ofDigits_digits]
  funext i;by_cases hi:i=dst <;> simp [cleared,hi,Function.update]

private theorem markFile {w : ℕ} (file : File w) (base n : ℕ) (lo:6 ≤ base) (hOne:file Reg.one=1) (hZero:file Reg.zero=0) :
    evalList file (mark base n)=fun i=>if base ≤ i ∧ i<base+n then (if i=base then 0-1 else 0) else file i := by
  induction n with
  | zero=>funext i;simp [mark,evalList]
  | succ n ih=>
    rw [mark,List.range_succ,List.map_append,evalAppend]
    change evalList (evalList file (mark base n)) [if n=0 then .core (.sub (base+n) Reg.zero Reg.one) else clear (base+n)]=_
    rw [ih]
    have f4:¬(base ≤ Reg.one ∧ Reg.one<base+n):=by unfold Reg.one;omega
    have f5:¬(base ≤ Reg.zero ∧ Reg.zero<base+n):=by unfold Reg.zero;omega
    funext j
    by_cases hz:n=0
    · subst n
      have empty (i : ℕ):¬(base ≤ i ∧ i < base):=by omega
      by_cases hj:j=base
      · subst j;simp [evalList,eval,Function.update,empty,hZero,hOne]
      · have out:¬(base ≤ j ∧ j < base+1):=by omega
        simp [hj,evalList,eval,Function.update,empty,hZero,hOne,out,show ¬(base ≤ j ∧ j ≤ base) by omega]
    · by_cases eq:j=base+n
      · subst j;simp [hz,evalList,eval,clear,copy,Function.update,hOne,hZero,f4,f5,show base+n≠base by omega]
      · by_cases inside:base ≤ j ∧ j < base+n
        · have extended:base ≤ j ∧ j < base+(n+1):=by omega
          simp [hz,eq,inside,extended,evalList,eval,clear,copy,Function.update,hOne,hZero,f4,f5]
        · have outside:¬(base ≤ j ∧ j < base+(n+1)):=by omega
          simp [hz,eq,inside,outside,evalList,eval,clear,copy,Function.update,hOne,hZero,f4,f5]

private theorem word {w x : ℕ} (h:x<2^w) : (BitVec.ofNat w x).toNat=x:=by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
private theorem floorWord {w k : ℕ} (hw:5≤w) (kFits:k<2^w) :
    (1:BitVec w) <<< (BitVec.ofNat w k).toNat=BitVec.ofNat w (2^k) := by
  have p8:32≤2^w := Nat.pow_le_pow_right (by decide : 0<2) hw
  apply BitVec.eq_of_toNat_eq
  rw [word kFits,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat]
  change ((BitVec.ofNat w 1).toNat <<< k) % 2^w=2^k%2^w
  rw [word (by omega),Nat.shiftLeft_eq,Nat.one_mul]
private theorem phaseWord {w n : ℕ} (hw:5≤w) (fit:n+7<2^w) :
    (BitVec.ofNat w n+BitVec.ofNat w 7)/BitVec.ofNat w 8=BitVec.ofNat w (phaseLength n) := by
  have p8:32≤2^w := Nat.pow_le_pow_right (by decide : 0<2) hw
  rw [←BitVec.ofNat_add,BitVec.udiv_def,word fit,word (by omega)]
  rfl
private theorem regionWord {w : ℕ} (hw:5≤w) :
    (((0:BitVec w)-1) >>> (BitVec.ofNat w 5).toNat)+1=BitVec.ofNat w (2^(w-5)) := by
  have p8:32≤2^w := Nat.pow_le_pow_right (by decide : 0<2) hw
  have powers : 2^w=2^(w-5)*32 := by rw [←show (2:ℕ)^5=32 from rfl,←pow_add];congr 1;omega
  have pos : 0<2^(w-5):=pow_pos (by decide) _
  have high : (((0:BitVec w)-1) >>> (BitVec.ofNat w 5).toNat).toNat=2^(w-5)-1 := by
    have negWord : (0:BitVec w)-1=BitVec.allOnes w := (BitVec.zero_sub _).trans (BitVec.neg_one_eq_allOnes (w:=w))
    rw [negWord,word (by omega),BitVec.toNat_ushiftRight,BitVec.toNat_allOnes,Nat.shiftRight_eq_div_pow]
    change (2^w-1)/32=2^(w-5)-1;omega
  have eq: ((0:BitVec w)-1) >>> (BitVec.ofNat w 5).toNat=BitVec.ofNat w (2^(w-5)-1) := by
    apply BitVec.eq_of_toNat_eq;rw [high,word (by omega)]
  rw [eq];change BitVec.ofNat w (2^(w-5)-1)+BitVec.ofNat w 1=_
  rw [←BitVec.ofNat_add];congr 1;omega
private theorem minusWord (w : ℕ) : (0:BitVec w)-1=BitVec.ofNat w (2^w-1) := by
  apply BitVec.eq_of_toNat_eq
  have negWord : (0:BitVec w)-1=BitVec.allOnes w := (BitVec.zero_sub _).trans (BitVec.neg_one_eq_allOnes (w:=w))
  rw [negWord,BitVec.toNat_allOnes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact Nat.sub_one_lt (Nat.ne_of_gt (pow_pos (by decide) _))

private def startHeader : BankProgram :=
  [.core (.one Reg.one),.core (.sub Reg.zero Reg.one Reg.one),.core (.read Reg.k)]
private def params (cap slice : ℕ) : List (ℕ×ℕ) :=
  [(Reg.two,2),(Reg.three,3),(Reg.five,5),(Reg.seven,7),(Reg.eight,8),(Reg.cap,cap),(Reg.initQuota,slice),(Reg.workFactor,131072)]
private def loadParams (xs:List (ℕ×ℕ)) : BankProgram:=xs.flatMap fun p=>loadNat p.1 p.2
private def setFields : BankProgram :=
    [.core (.shl Reg.minimum Reg.one Reg.k),copy Reg.scale Reg.minimum,
     .core (.add Reg.rounds Reg.scale Reg.seven),.core (.udiv Reg.rounds Reg.rounds Reg.eight),
     copy (Reg.clockBase+4) Reg.one,copy (Reg.clockBase+5) Reg.zero,
     copy (Reg.clockBase+6) Reg.cap,copy (Reg.clockBase+13) Reg.seven,copy (Reg.clockBase+14) Reg.eight,
     clear Reg.live,copy Reg.background Reg.one,copy Reg.retired Reg.two,
     copy (Reg.queueBase+2) Reg.one,copy (Reg.queueBase+3) Reg.zero,
     copy (Reg.retireBase+3) Reg.zero,copy (Reg.retireBase+4) Reg.one,
     .core (.sub Reg.wordMinusOne Reg.zero Reg.one),.core (.shr Reg.regionStride Reg.wordMinusOne Reg.five),
     inc Reg.regionStride,copy Reg.oldText Reg.regionStride,
     .core (.add Reg.nextText Reg.oldText Reg.regionStride),.core (.add Reg.frozenLog Reg.nextText Reg.regionStride),
     .core (.add Reg.openLog Reg.frozenLog Reg.regionStride),.core (.add Reg.treeScratch Reg.openLog Reg.regionStride),
     copy Reg.booting Reg.one,copy Reg.tag Reg.k,copy Reg.position Reg.minimum,copy Reg.headerLeft Reg.two,
     clear Reg.rawLeft]
private def setupData (R : Program) (cap slice : ℕ) :=
  loadParams (params cap slice)++setFields++mark (sourceMarks R 0) R.length
private theorem startShape (R : Program) (cap slice : ℕ) (loc : Label→ℕ) :
  block R cap slice loc .start=startHeader++setupData R cap slice++[jump (loc .runLive)] := by
  simp [block,startHeader,setupData,loadParams,params,setFields,List.append_assoc,List.flatMap]
private theorem fieldsPlain : setFields.all plain=true := by decide
private theorem setupPlain (R : Program) (cap slice : ℕ) : ∀op∈setupData R cap slice,plain op=true :=by
  intro op hi;unfold setupData at hi
  rcases List.mem_append.mp hi with h|m
  · rcases List.mem_append.mp h with h|f
    · obtain ⟨x,_,hx⟩:=List.mem_flatMap.mp h;exact loadPlain _ _ op hx
    · exact List.all_eq_true.mp fieldsPlain _ f
  · exact markPlain _ _ op m
private def writePairs {w : ℕ} (f:File w) (xs:List (ℕ×ℕ)) :=xs.foldl (fun g p=>Function.update g p.1 (BitVec.ofNat w p.2)) f
private theorem readPairs {w : ℕ} (xs : List (ℕ×ℕ)) (i : ℕ) :
    writePairs (fun _=>(0:BitVec w)) xs i=BitVec.ofNat w ((xs.reverse.lookup i).getD 0) :=by
  induction xs using List.reverseRecOn with
  | nil=>rfl
  | append_singleton fs p ih=>
    obtain ⟨j,v⟩:=p;by_cases eq:i=j
    · subst i;simp [writePairs,List.foldl_append,List.lookup]
    · have beq : (i==j)=false:=beq_eq_false_iff_ne.mpr eq
      simpa [writePairs,List.foldl_append,List.lookup,beq,eq,Ne.symm eq,Function.update] using ih
private theorem loadFile {w : ℕ} (f:File w) (xs:List (ℕ×ℕ)) (hOne:f Reg.one=1)
    (hZero:f Reg.zero=0) (reserved:∀p∈xs,6≤p.1) : evalList f (loadParams xs)=writePairs f xs :=by
  induction xs generalizing f with
  | nil=>rfl
  | cons p xs ih=>
    obtain ⟨dst,v⟩:=p
    have bound:6 ≤ dst:=reserved (dst,v) (by simp)
    have no1:dst ≠ Reg.one:=by unfold Reg.one;omega
    have no0:dst ≠ Reg.zero:=by unfold Reg.zero;omega
    change evalList f (loadNat dst v++loadParams xs)=writePairs (Function.update f dst (BitVec.ofNat w v)) xs
    rw [evalAppend,constantFile f dst v hOne hZero no1]
    exact ih _ (by simp [Ne.symm no1,hOne]) (by simp [Ne.symm no0,hZero]) (fun p hp=>reserved p (by simp [hp]))
private theorem paramHigh (cap slice : ℕ) (p : ℕ×ℕ) (h:p∈params cap slice):6≤p.1:=by
  simp [params] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Reg.two,Reg.three,Reg.five,Reg.seven,Reg.eight,Reg.cap,Reg.initQuota,Reg.workFactor]

private theorem strideQuot {w : ℕ} (hw:5≤w) : ((0:BitVec w)-1) >>> (BitVec.ofNat w 5).toNat=BitVec.ofNat w (2^(w-5)-1) := by
  have p:0 < 2^(w-5):=pow_pos (by decide) _
  apply add_right_cancel (b:=(1:BitVec w))
  rw [regionWord hw]
  change BitVec.ofNat w (2^(w-5))=BitVec.ofNat w (2^(w-5)-1)+BitVec.ofNat w 1
  rw [←BitVec.ofNat_add];congr 1;omega
private def constants (k : ℕ) := [(4,1),(80,k)]
private def fields (w k cap : ℕ) : List (ℕ×ℕ) := let scale:=2^k; let stride:=2^(w-5);
  [(34,scale),(47,scale),(33,scale+7),(33,phaseLength scale),(36,1),(37,0),(38,cap),(45,7),(46,8),(41,0),(42,1),(43,2),(66,1),(67,0),(51,0),(52,1),(115,2^w-1),(89,stride-1),(89,stride),(90,stride),(91,2*stride),(92,3*stride),(93,4*stride),(94,5*stride),(81,1),(16,k),(17,scale),(21,2),(20,0)]
private theorem fixedFile {w : ℕ} (f:File w) (k cap : ℕ) (hw:5 ≤ w) (kw:k<2^w) (sw:2^k+7<2^w)
    (r4:f 4=1) (r5:f 5=0) (r80:f 80=BitVec.ofNat w k) (r83:f 83=BitVec.ofNat w cap)
    (r84:f 84=BitVec.ofNat w 2) (r86:f 86=BitVec.ofNat w 5) (r87:f 87=BitVec.ofNat w 7) (r88:f 88=BitVec.ofNat w 8) :
    evalList f setFields=writePairs f (fields w k cap) := by
  let scale:=2^k
  let stride:=2^(w-5)
  have sp:0<stride:=pow_pos (by decide) _

  let m1:=Function.update f 34 (BitVec.ofNat w (scale))
  have a1:f 4=BitVec.ofNat w (1):=r4
  have b1:f 80=BitVec.ofNat w (k):=r80
  have e1:eval f (.core (.shl 34 4 80))=m1:=by
    apply congrArg (Function.update f 34) (show (f 4 <<< (f 80).toNat)=BitVec.ofNat w (scale) from ?_)
    rw [a1,b1] <;> simpa [scale] using floorWord hw kw
  have v1:m1 34=BitVec.ofNat w (scale):=rfl
  let m2:=Function.update m1 47 (BitVec.ofNat w (scale))
  have a2:m1 34=BitVec.ofNat w (scale):=v1
  have b2:m1 5=BitVec.ofNat w (0):=r5
  have e2:eval m1 (.core (.add 47 34 5))=m2:=by
    apply congrArg (Function.update m1 47) (show (m1 34 + m1 5)=BitVec.ofNat w (scale) from ?_)
    rw [a2,b2] <;> simp
  have v2:m2 47=BitVec.ofNat w (scale):=rfl
  let m3:=Function.update m2 33 (BitVec.ofNat w (scale+7))
  have a3:m2 47=BitVec.ofNat w (scale):=v2
  have b3:m2 87=BitVec.ofNat w (7):=r87
  have e3:eval m2 (.core (.add 33 47 87))=m3:=by
    apply congrArg (Function.update m2 33) (show (m2 47 + m2 87)=BitVec.ofNat w (scale+7) from ?_)
    rw [a3,b3] <;> rw [BitVec.ofNat_add]
  have v3:m3 33=BitVec.ofNat w (scale+7):=rfl
  let m4:=Function.update m3 33 (BitVec.ofNat w (phaseLength scale))
  have a4:m3 33=BitVec.ofNat w (scale+7):=v3
  have b4:m3 88=BitVec.ofNat w (8):=r88
  have e4:eval m3 (.core (.udiv 33 33 88))=m4:=by
    apply congrArg (Function.update m3 33) (show (m3 33 / m3 88)=BitVec.ofNat w (phaseLength scale) from ?_)
    rw [a4,b4] <;> rw [BitVec.ofNat_add];exact phaseWord hw sw
  have v4:m4 33=BitVec.ofNat w (phaseLength scale):=rfl
  let m5:=Function.update m4 36 (BitVec.ofNat w (1))
  have a5:m4 4=BitVec.ofNat w (1):=r4
  have b5:m4 5=BitVec.ofNat w (0):=r5
  have e5:eval m4 (.core (.add 36 4 5))=m5:=by
    apply congrArg (Function.update m4 36) (show (m4 4 + m4 5)=BitVec.ofNat w (1) from ?_)
    rw [a5,b5] <;> simp
  have v5:m5 36=BitVec.ofNat w (1):=rfl
  let m6:=Function.update m5 37 (BitVec.ofNat w (0))
  have a6:m5 5=BitVec.ofNat w (0):=r5
  have b6:m5 5=BitVec.ofNat w (0):=r5
  have e6:eval m5 (.core (.add 37 5 5))=m6:=by
    apply congrArg (Function.update m5 37) (show (m5 5 + m5 5)=BitVec.ofNat w (0) from ?_)
    rw [a6] <;> simp
  have v6:m6 37=BitVec.ofNat w (0):=rfl
  let m7:=Function.update m6 38 (BitVec.ofNat w (cap))
  have a7:m6 83=BitVec.ofNat w (cap):=r83
  have b7:m6 5=BitVec.ofNat w (0):=r5
  have e7:eval m6 (.core (.add 38 83 5))=m7:=by
    apply congrArg (Function.update m6 38) (show (m6 83 + m6 5)=BitVec.ofNat w (cap) from ?_)
    rw [a7,b7] <;> simp
  have v7:m7 38=BitVec.ofNat w (cap):=rfl
  let m8:=Function.update m7 45 (BitVec.ofNat w (7))
  have a8:m7 87=BitVec.ofNat w (7):=r87
  have b8:m7 5=BitVec.ofNat w (0):=r5
  have e8:eval m7 (.core (.add 45 87 5))=m8:=by
    apply congrArg (Function.update m7 45) (show (m7 87 + m7 5)=BitVec.ofNat w (7) from ?_)
    rw [a8,b8] <;> simp
  have v8:m8 45=BitVec.ofNat w (7):=rfl
  let m9:=Function.update m8 46 (BitVec.ofNat w (8))
  have a9:m8 88=BitVec.ofNat w (8):=r88
  have b9:m8 5=BitVec.ofNat w (0):=r5
  have e9:eval m8 (.core (.add 46 88 5))=m9:=by
    apply congrArg (Function.update m8 46) (show (m8 88 + m8 5)=BitVec.ofNat w (8) from ?_)
    rw [a9,b9] <;> simp
  have v9:m9 46=BitVec.ofNat w (8):=rfl
  let m10:=Function.update m9 41 (BitVec.ofNat w (0))
  have a10:m9 5=BitVec.ofNat w (0):=r5
  have b10:m9 5=BitVec.ofNat w (0):=r5
  have e10:eval m9 (.core (.add 41 5 5))=m10:=by
    apply congrArg (Function.update m9 41) (show (m9 5 + m9 5)=BitVec.ofNat w (0) from ?_)
    rw [a10] <;> simp
  have v10:m10 41=BitVec.ofNat w (0):=rfl
  let m11:=Function.update m10 42 (BitVec.ofNat w (1))
  have a11:m10 4=BitVec.ofNat w (1):=r4
  have b11:m10 5=BitVec.ofNat w (0):=r5
  have e11:eval m10 (.core (.add 42 4 5))=m11:=by
    apply congrArg (Function.update m10 42) (show (m10 4 + m10 5)=BitVec.ofNat w (1) from ?_)
    rw [a11,b11] <;> simp
  have v11:m11 42=BitVec.ofNat w (1):=rfl
  let m12:=Function.update m11 43 (BitVec.ofNat w (2))
  have a12:m11 84=BitVec.ofNat w (2):=r84
  have b12:m11 5=BitVec.ofNat w (0):=r5
  have e12:eval m11 (.core (.add 43 84 5))=m12:=by
    apply congrArg (Function.update m11 43) (show (m11 84 + m11 5)=BitVec.ofNat w (2) from ?_)
    rw [a12,b12] <;> simp
  have v12:m12 43=BitVec.ofNat w (2):=rfl
  let m13:=Function.update m12 66 (BitVec.ofNat w (1))
  have a13:m12 4=BitVec.ofNat w (1):=r4
  have b13:m12 5=BitVec.ofNat w (0):=r5
  have e13:eval m12 (.core (.add 66 4 5))=m13:=by
    apply congrArg (Function.update m12 66) (show (m12 4 + m12 5)=BitVec.ofNat w (1) from ?_)
    rw [a13,b13] <;> simp
  have v13:m13 66=BitVec.ofNat w (1):=rfl
  let m14:=Function.update m13 67 (BitVec.ofNat w (0))
  have a14:m13 5=BitVec.ofNat w (0):=r5
  have b14:m13 5=BitVec.ofNat w (0):=r5
  have e14:eval m13 (.core (.add 67 5 5))=m14:=by
    apply congrArg (Function.update m13 67) (show (m13 5 + m13 5)=BitVec.ofNat w (0) from ?_)
    rw [a14] <;> simp
  have v14:m14 67=BitVec.ofNat w (0):=rfl
  let m15:=Function.update m14 51 (BitVec.ofNat w (0))
  have a15:m14 5=BitVec.ofNat w (0):=r5
  have b15:m14 5=BitVec.ofNat w (0):=r5
  have e15:eval m14 (.core (.add 51 5 5))=m15:=by
    apply congrArg (Function.update m14 51) (show (m14 5 + m14 5)=BitVec.ofNat w (0) from ?_)
    rw [a15] <;> simp
  have v15:m15 51=BitVec.ofNat w (0):=rfl
  let m16:=Function.update m15 52 (BitVec.ofNat w (1))
  have a16:m15 4=BitVec.ofNat w (1):=r4
  have b16:m15 5=BitVec.ofNat w (0):=r5
  have e16:eval m15 (.core (.add 52 4 5))=m16:=by
    apply congrArg (Function.update m15 52) (show (m15 4 + m15 5)=BitVec.ofNat w (1) from ?_)
    rw [a16,b16] <;> simp
  have v16:m16 52=BitVec.ofNat w (1):=rfl
  let m17:=Function.update m16 115 (BitVec.ofNat w (2^w-1))
  have a17:m16 5=BitVec.ofNat w (0):=r5
  have b17:m16 4=BitVec.ofNat w (1):=r4
  have e17:eval m16 (.core (.sub 115 5 4))=m17:=by
    apply congrArg (Function.update m16 115) (show (m16 5 - m16 4)=BitVec.ofNat w (2^w-1) from ?_)
    rw [a17,b17] <;> exact minusWord w
  have v17:m17 115=BitVec.ofNat w (2^w-1):=rfl
  let m18:=Function.update m17 89 (BitVec.ofNat w (stride-1))
  have a18:m17 115=BitVec.ofNat w (2^w-1):=v17
  have b18:m17 86=BitVec.ofNat w (5):=r86
  have e18:eval m17 (.core (.shr 89 115 86))=m18:=by
    apply congrArg (Function.update m17 89) (show (m17 115 >>> (m17 86).toNat)=BitVec.ofNat w (stride-1) from ?_)
    rw [a18,b18] <;> rw [←minusWord];exact strideQuot hw
  have v18:m18 89=BitVec.ofNat w (stride-1):=rfl
  let m19:=Function.update m18 89 (BitVec.ofNat w (stride))
  have a19:m18 89=BitVec.ofNat w (stride-1):=v18
  have b19:m18 4=BitVec.ofNat w (1):=r4
  have e19:eval m18 (.core (.add 89 89 4))=m19:=by
    apply congrArg (Function.update m18 89) (show (m18 89 + m18 4)=BitVec.ofNat w (stride) from ?_)
    rw [a19,b19] <;> rw [←BitVec.ofNat_add];congr 1;omega
  have v19:m19 89=BitVec.ofNat w (stride):=rfl
  let m20:=Function.update m19 90 (BitVec.ofNat w (stride))
  have a20:m19 89=BitVec.ofNat w (stride):=v19
  have b20:m19 5=BitVec.ofNat w (0):=r5
  have e20:eval m19 (.core (.add 90 89 5))=m20:=by
    apply congrArg (Function.update m19 90) (show (m19 89 + m19 5)=BitVec.ofNat w (stride) from ?_)
    rw [a20,b20] <;> simp
  have v20:m20 90=BitVec.ofNat w (stride):=rfl
  let m21:=Function.update m20 91 (BitVec.ofNat w (2*stride))
  have a21:m20 90=BitVec.ofNat w (stride):=v20
  have b21:m20 89=BitVec.ofNat w (stride):=v19
  have e21:eval m20 (.core (.add 91 90 89))=m21:=by
    apply congrArg (Function.update m20 91) (show (m20 90 + m20 89)=BitVec.ofNat w (2*stride) from ?_)
    rw [a21,b21] <;> rw [←BitVec.ofNat_add];congr 1;omega
  have v21:m21 91=BitVec.ofNat w (2*stride):=rfl
  let m22:=Function.update m21 92 (BitVec.ofNat w (3*stride))
  have a22:m21 91=BitVec.ofNat w (2*stride):=v21
  have b22:m21 89=BitVec.ofNat w (stride):=v19
  have e22:eval m21 (.core (.add 92 91 89))=m22:=by
    apply congrArg (Function.update m21 92) (show (m21 91 + m21 89)=BitVec.ofNat w (3*stride) from ?_)
    rw [a22,b22] <;> rw [←BitVec.ofNat_add];congr 1;omega
  have v22:m22 92=BitVec.ofNat w (3*stride):=rfl
  let m23:=Function.update m22 93 (BitVec.ofNat w (4*stride))
  have a23:m22 92=BitVec.ofNat w (3*stride):=v22
  have b23:m22 89=BitVec.ofNat w (stride):=v19
  have e23:eval m22 (.core (.add 93 92 89))=m23:=by
    apply congrArg (Function.update m22 93) (show (m22 92 + m22 89)=BitVec.ofNat w (4*stride) from ?_)
    rw [a23,b23] <;> rw [←BitVec.ofNat_add];congr 1;omega
  have v23:m23 93=BitVec.ofNat w (4*stride):=rfl
  let m24:=Function.update m23 94 (BitVec.ofNat w (5*stride))
  have a24:m23 93=BitVec.ofNat w (4*stride):=v23
  have b24:m23 89=BitVec.ofNat w (stride):=v19
  have e24:eval m23 (.core (.add 94 93 89))=m24:=by
    apply congrArg (Function.update m23 94) (show (m23 93 + m23 89)=BitVec.ofNat w (5*stride) from ?_)
    rw [a24,b24] <;> rw [←BitVec.ofNat_add];congr 1;omega
  have v24:m24 94=BitVec.ofNat w (5*stride):=rfl
  let m25:=Function.update m24 81 (BitVec.ofNat w (1))
  have a25:m24 4=BitVec.ofNat w (1):=r4
  have b25:m24 5=BitVec.ofNat w (0):=r5
  have e25:eval m24 (.core (.add 81 4 5))=m25:=by
    apply congrArg (Function.update m24 81) (show (m24 4 + m24 5)=BitVec.ofNat w (1) from ?_)
    rw [a25,b25] <;> simp
  have v25:m25 81=BitVec.ofNat w (1):=rfl
  let m26:=Function.update m25 16 (BitVec.ofNat w (k))
  have a26:m25 80=BitVec.ofNat w (k):=r80
  have b26:m25 5=BitVec.ofNat w (0):=r5
  have e26:eval m25 (.core (.add 16 80 5))=m26:=by
    apply congrArg (Function.update m25 16) (show (m25 80 + m25 5)=BitVec.ofNat w (k) from ?_)
    rw [a26,b26] <;> simp
  have v26:m26 16=BitVec.ofNat w (k):=rfl
  let m27:=Function.update m26 17 (BitVec.ofNat w (scale))
  have a27:m26 34=BitVec.ofNat w (scale):=v1
  have b27:m26 5=BitVec.ofNat w (0):=r5
  have e27:eval m26 (.core (.add 17 34 5))=m27:=by
    apply congrArg (Function.update m26 17) (show (m26 34 + m26 5)=BitVec.ofNat w (scale) from ?_)
    rw [a27,b27] <;> simp
  have v27:m27 17=BitVec.ofNat w (scale):=rfl
  let m28:=Function.update m27 21 (BitVec.ofNat w (2))
  have a28:m27 84=BitVec.ofNat w (2):=r84
  have b28:m27 5=BitVec.ofNat w (0):=r5
  have e28:eval m27 (.core (.add 21 84 5))=m28:=by
    apply congrArg (Function.update m27 21) (show (m27 84 + m27 5)=BitVec.ofNat w (2) from ?_)
    rw [a28,b28] <;> simp
  have v28:m28 21=BitVec.ofNat w (2):=rfl
  let m29:=Function.update m28 20 (BitVec.ofNat w (0))
  have a29:m28 5=BitVec.ofNat w (0):=r5
  have b29:m28 5=BitVec.ofNat w (0):=r5
  have e29:eval m28 (.core (.add 20 5 5))=m29:=by
    apply congrArg (Function.update m28 20) (show (m28 5 + m28 5)=BitVec.ofNat w (0) from ?_)
    rw [a29] <;> simp
  have v29:m29 20=BitVec.ofNat w (0):=rfl
  change eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (eval (f) (.core (.shl 34 4 80))) (.core (.add 47 34 5))) (.core (.add 33 47 87))) (.core (.udiv 33 33 88))) (.core (.add 36 4 5))) (.core (.add 37 5 5))) (.core (.add 38 83 5))) (.core (.add 45 87 5))) (.core (.add 46 88 5))) (.core (.add 41 5 5))) (.core (.add 42 4 5))) (.core (.add 43 84 5))) (.core (.add 66 4 5))) (.core (.add 67 5 5))) (.core (.add 51 5 5))) (.core (.add 52 4 5))) (.core (.sub 115 5 4))) (.core (.shr 89 115 86))) (.core (.add 89 89 4))) (.core (.add 90 89 5))) (.core (.add 91 90 89))) (.core (.add 92 91 89))) (.core (.add 93 92 89))) (.core (.add 94 93 89))) (.core (.add 81 4 5))) (.core (.add 16 80 5))) (.core (.add 17 34 5))) (.core (.add 21 84 5))) (.core (.add 20 5 5))=m29
  rw [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29]

private theorem concatWrites {w : ℕ} (f:File w) (xs ys : List (ℕ×ℕ)) :
    writePairs f (xs++ys)=writePairs (writePairs f xs) ys:=List.foldl_append
private theorem startMem (R : Program) (w k cap slice : ℕ) (hw:5 ≤ w) (kw:k<2^w) (sw:2^k+7<2^w) :
    let input:=writePairs (fun _=>(0:BitVec w)) (constants k);
    let entries:=constants k++params cap slice++fields w k cap;
    evalList input (setupData R cap slice)=fun i=>
      if 128 ≤ i ∧ i<128+R.length then (if i=128 then 0-1 else 0)
      else BitVec.ofNat w ((entries.reverse.lookup i).getD 0) :=by
  intro input entries
  let f:=writePairs input (params cap slice)
  have high:=paramHigh cap slice
  have loaded:evalList input (loadParams (params cap slice))=f:=loadFile _ _ rfl rfl high
  have initFields:evalList f setFields=writePairs f (fields w k cap):=fixedFile f k cap hw kw sw rfl rfl rfl rfl rfl rfl rfl rfl
  rw [setupData,evalAppend,evalAppend,loaded,initFields]
  have addressEq:sourceMarks R 0=128:=by simp [sourceMarks]
  rw [addressEq,markFile _ 128 R.length (by decide) rfl rfl]
  funext i
  have collect:writePairs f (fields w k cap)=writePairs (fun _=>(0:BitVec w)) entries:=by
    dsimp [f,input,entries];rw [concatWrites,concatWrites]
  rw [collect,readPairs]

private theorem headerRun {w k : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (link:Linked L 0 startHeader) :
    let c:=bankInit w [k];let d:=bankRun L ω c 3;
    d.cpu.pc=3 ∧ d.cpu.input=[] ∧ d.cpu.output=[] ∧ d.cpu.coinPos=0 ∧
    d.cpu.mem=writePairs (fun _=>0) (constants k) ∧ ∀j≤3,(bankRun L ω c j).cells=0 :=by
  let c:=bankInit w [k]
  let x:=put c 1 4 1
  have pc1:L[0]?=some (.core (.one 4)):=link 0 (by decide)
  have h1:bankRun L ω c 1=x:=next (show bankRun L ω c 0=c by rfl) (by
    simp [bankStep,step,show c.cpu.pc=0 from rfl,pc1,List.getElem?_map,BankInstr.coreOpcode,x,put,Config.assign])
  let y:=put x 2 5 0
  have pc2:L[1]?=some (.core (.sub 5 4 4)):=link 1 (by decide)
  have h2:bankRun L ω c 2=y:=next h1 (subAt rfl pc2 _ (by simp))
  let tmp:=put y 3 80 (BitVec.ofNat w k)
  let z:BankConfig w:={tmp with cpu:={tmp.cpu with input:=[]}}
  have pc3:L[2]?=some (.core (.read 80)):=link 2 (by decide)
  have h3:bankRun L ω c 3=z:=next h2 (by
    simp [bankStep,step,show y.cpu.pc=2 from rfl,pc3,List.getElem?_map,BankInstr.coreOpcode,show y.cpu.input=[k] from rfl,z,tmp,put,Config.assign])
  dsimp only;change (bankRun L ω c 3).cpu.pc=3 ∧ _;rw [h3]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · funext i
    by_cases v:i=80
    · subst i;rfl
    · by_cases s:i=4
      · subst i;rfl
      · by_cases b:i=5
        · subst i;rfl
        · simp [constants,writePairs,z,tmp,y,x,c,put,bankInit,initConfig,Config.assign,Function.update,v,s,b]
  · intro j hj;interval_cases j
    · rfl
    · change (bankRun L ω c 1).cells=0;rw [h1];rfl
    · change (bankRun L ω c 2).cells=0;rw [h2];rfl
    · change (bankRun L ω c 3).cells=0;rw [h3];rfl

private theorem dispatchIsArithmetic (R : Program) (cap slice : ℕ) (loc : Label→ℕ) (L : BankProgram)
    (ok : Linked L (loc .runLive) (block R cap slice loc .runLive)) (j : ℕ) :
    L[loc .runLive]?≠some (.core (.read j)) := by
  have p:=ok 0 (by change 0<5;decide)
  have head:(block R cap slice loc .runLive)[0]?=some (.core (.sub Reg.tmp Reg.live Reg.one)):=rfl
  rw [Nat.add_zero,head] at p
  rw [p];intro h;cases h
private theorem dispatchKnown (linked : LinkedProgramSpec) (R : Program) (cap slice j : ℕ) :
    (program R cap slice)[address R cap slice .runLive]?≠some (.core (.read j)) :=
  dispatchIsArithmetic R cap slice (address R cap slice) (program R cap slice) ((linked R cap slice).2 .runLive) j

private theorem bootstrapExecution (R : Program) (cap slice w k : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (entrance : loc .start=0) (startLinked : Linked L (loc .start) (block R cap slice loc .start))
    (dispatch : ∀ j,L[loc .runLive]?≠some (.core (.read j)))
    (wide : 5 ≤ w) (kFits : k<2^w) (scaleFits : 2^k+7<2^w) (ω : ℕ→BitVec w) :
    let c:=bankInit w [k];
    let scale:=2^k;let stride:=2^(w-5);
    let entries : List (ℕ×ℕ):=[(4,1),(80,k),(84,2),(85,3),(86,5),(87,7),(88,8),(83,cap),(101,slice),(114,131072)]++
      [(34,scale),(47,scale),(33,scale+7),(33,phaseLength scale),(36,1),(37,0),(38,cap),(45,7),(46,8),(41,0),(42,1),(43,2),(66,1),(67,0),(51,0),(52,1),(115,2^w-1),(89,stride-1),(89,stride),(90,stride),(91,2*stride),(92,3*stride),(93,4*stride),(94,5*stride),(81,1),(16,k),(17,scale),(21,2),(20,0)];
    let ticks:=(block R cap slice loc .start).length;let d:=bankRun L ω c ticks;
    d.cpu.pc=loc .runLive ∧ d.cpu.input=[] ∧ d.cpu.output=[] ∧ d.cpu.coinPos=0 ∧
    (∀ i,d.cpu.mem i=if 128 ≤ i ∧ i<128+R.length then (if i=128 then 0-1 else 0)
        else BitVec.ofNat w ((entries.reverse.lookup i).getD 0)) ∧
    SourcePCMarks d (sourceMarks R 0) R.length 0 ∧ JobInput d (initConfig w [k,scale]) [k,scale] ∧
    ∀ j ≤ ticks, (bankRun L ω c j).cells=0 ∧ ¬BankCompleted L (bankRun L ω c j) :=by
  intro c scale stride entries ticks d
  let data:=setupData R cap slice
  let initial:=bankRun L ω c 3
  let phase:=bankRun L ω initial data.length
  have entry0:loc .start=0:=entrance
  have totalLink:Linked L 0 (startHeader++data++[jump (loc .runLive)]):=by
    have ok:=startLinked
    rwa [entry0,startShape] at ok
  have hh:Linked L 0 startHeader:=prefixLink (prefixLink totalLink)
  have hd:Linked L 3 data:=suffixLink (prefixLink totalLink)
  obtain ⟨p3,inp3,out3,coin3,mem3,aCells⟩:=headerRun (w:=w) (k:=k) L ω hh
  obtain ⟨pN,mN,iN,oN,coinsN,bCells⟩:=straight L ω data 3 initial p3 hd (setupPlain R cap slice)
  let after:=3+data.length
  have finalOp:L[after]?=some (.core (.jmp (loc .runLive))):=by
    have v:=suffixLink totalLink 0 (by change 0<1;decide)
    have addrEq:0+(startHeader++data).length+0=after:=by rw [List.length_append];change 0+(3+data.length)+0=3+data.length;omega
    rw [addrEq] at v;exact v
  have eN:bankRun L ω c after=phase:=runAdd L ω c 3 _
  have last:bankRun L ω c (after+1)=go phase (loc .runLive):=next eN (jumpAt pN finalOp)
  have allLength:ticks=after+1:=by dsimp [ticks,after,data];rw [startShape];simp [startHeader];omega
  have endEq:d=go phase (loc .runLive):=by change bankRun L ω c ticks=_;rw [allLength,last]
  have mem : ∀j,d.cpu.mem j=(if 128 ≤ j ∧ j<128+R.length then (if j=128 then 0-1 else 0)
      else BitVec.ofNat w ((entries.reverse.lookup j).getD 0)) :=by
    intro j;rw [endEq,readGo]
    change (bankRun L ω initial data.length).cpu.mem j=_
    rw [mN]
    have start:initial.cpu.mem=writePairs (fun _=>0) (constants k):=mem3
    rw [start]
    exact congrFun (startMem R w k cap slice wide kFits scaleFits) j
  have pcFinal:d.cpu.pc=loc .runLive:=endEq▸rfl
  have inputFinal:d.cpu.input=[]:=endEq▸iN.trans inp3
  refine ⟨pcFinal,inputFinal,endEq▸oN.trans out3,endEq▸coinsN.trans coin3,mem,?_,?_,?_⟩
  · intro j hj
    have base:sourceMarks R 0=128:=by simp [sourceMarks]
    have inside : 128 ≤ 128+j ∧ 128+j < 128+R.length :=by omega
    rw [base,mem,if_pos inside]
    by_cases eq:j=0 <;> simp [eq]
  · have read (j : ℕ) (lo:j<128) : d.cpu.mem j=BitVec.ofNat w ((entries.reverse.lookup j).getD 0):= by
      have outside : ¬(128 ≤ j ∧ j < 128+R.length) :=by omega
      rw [mem,if_neg outside]
    refine ⟨by change 2 ≤ 3;decide,?_,?_,?_,?_⟩
    · exact read 21 (by decide)
    · rw [inputFinal];exact read 20 (by decide)
    · intro i hi;change i<2 at hi;interval_cases i
      · exact read 16 (by decide)
      · exact read 17 (by decide)
    · rw [inputFinal];rfl
  · have never:∀j≤ticks,¬BankCompleted L (bankRun L ω c j):=by
      apply noEarly L ω c ticks
      intro bad;obtain ⟨⟨j,op⟩,_⟩:=bad
      change L[d.cpu.pc]?=some (.core (.read j)) at op
      rw [pcFinal] at op
      exact dispatch j op
    intro j hj;refine ⟨?_,never j hj⟩
    by_cases pre:j≤3
    · exact aCells j pre
    by_cases middle:j≤after
    · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (show 3≤j by omega)
      rw [runAdd]
      exact (bCells v (by dsimp [after] at middle;omega)).trans (aCells 3 le_rfl)
    · have eq:j=after+1:=by omega
      rw [eq,last]
      change phase.cells=0
      exact (bCells data.length le_rfl).trans (aCells 3 le_rfl)

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap slice w k : ℕ)
    (wide : 5 ≤ w) (kFits : k<2^w) (scaleFits : 2^k+7<2^w) (ω : ℕ→BitVec w) :
    let L:=program R cap slice;let loc:=address R cap slice;let c:=bankInit w [k];
    let scale:=2^k;let stride:=2^(w-5);
    let entries : List (ℕ×ℕ):=[(4,1),(80,k),(84,2),(85,3),(86,5),(87,7),(88,8),(83,cap),(101,slice),(114,131072)]++
      [(34,scale),(47,scale),(33,scale+7),(33,phaseLength scale),(36,1),(37,0),(38,cap),(45,7),(46,8),(41,0),(42,1),(43,2),(66,1),(67,0),(51,0),(52,1),(115,2^w-1),(89,stride-1),(89,stride),(90,stride),(91,2*stride),(92,3*stride),(93,4*stride),(94,5*stride),(81,1),(16,k),(17,scale),(21,2),(20,0)];
    let ticks:=(block R cap slice loc .start).length;let d:=bankRun L ω c ticks;
    d.cpu.pc=loc .runLive ∧ d.cpu.input=[] ∧ d.cpu.output=[] ∧ d.cpu.coinPos=0 ∧
    (∀ i,d.cpu.mem i=if 128 ≤ i ∧ i<128+R.length then (if i=128 then 0-1 else 0)
        else BitVec.ofNat w ((entries.reverse.lookup i).getD 0)) ∧
    SourcePCMarks d (sourceMarks R 0) R.length 0 ∧ JobInput d (initConfig w [k,scale]) [k,scale] ∧
    ∀ j ≤ ticks, (bankRun L ω c j).cells=0 ∧ ¬BankCompleted L (bankRun L ω c j) := by
  exact bootstrapExecution R cap slice w k (program R cap slice) (address R cap slice) rfl
    ((linked R cap slice).2 .start) (dispatchKnown linked R cap slice) wide kFits scaleFits ω
