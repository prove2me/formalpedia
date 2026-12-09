-- Prove2me | solution 1 for DynApproxIdx.Main.native_fixed_scale_initialization
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:37:57.295859+00:00
-- url     : https://prove2.me/submissions/3306bf92-54db-4660-97a8-bf0c5a5078d5

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynApproxIdx.Main DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem little {R i : ℕ} {m : ℕ→ℕ} (num : i < 64) (small : m i < R) : (reg i).small R m := ⟨Or.inl num,small⟩
private theorem setting {R r v : ℕ} {s : NatState} {e : Expr} (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by subst v;exact .set fit
private theorem keepReg (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne neq]
private def fitsSet (R : ℕ) : List (ℕ×Expr)→NatState→Prop
  | [],_=>True
  | (r,e)::rest,s=>e.small R s.mem ∧ fitsSet R rest (s.put r (e.eval s.mem))
private theorem assign_run (R : ℕ) (xs : List (ℕ×Expr)) (s : NatState) (ok : fitsSet R xs s) :
    BEval R (setAll xs) s xs.length (setAllState xs s) := by
  induction xs generalizing s with
  | nil=>exact .skip _
  | cons z rest ih=>
    rcases z with ⟨r,e⟩
    simpa [setAll,setAllState,Nat.add_comm] using (.seq (.set ok.1) (ih _ ok.2) : BEval R (.seq (.set r e) (setAll rest)) s (1+rest.length) _)
private theorem assign_frame (xs : List (ℕ×Expr)) (s : NatState) :
    let d:=setAllState xs s
    d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉xs.map Prod.fst → d.mem j=s.mem j := by
  induction xs generalizing s with
  | nil=>exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons v l ih=>
    rcases v with ⟨r,e⟩;obtain ⟨i,o,keep⟩:=ih (s.put r (e.eval s.mem))
    exact ⟨i,o,fun j ex=>(keep _ (fun h=>ex (List.mem_cons_of_mem _ h))).trans (keepReg _ _ _ _ (by intro h;subst j;exact ex (List.mem_cons_self)))⟩

private def srcOK (R : ℕ) (m : ℕ→ℕ) : Source→Prop
  | .constant x=>x < R
  | .register i=>i < 64 ∧ m i < R
private def wordsAt (m : ℕ→ℕ) (p : ℕ) (xs : List ℕ) := ∀ j (h : j < xs.length),m (p+j)=xs[j]
private theorem fields_run (R r off addr : ℕ) (xs : List Source) (s : NatState) (rank : r < 64) (atR : s.mem r=addr)
    (heap : 128 ≤ addr) (size : addr+off+xs.length < R) (fits : ∀x∈xs,srcOK R s.mem x) :
    ∃d,BEval R (fields r off xs) s xs.length d ∧ d.input=s.input ∧ d.output=s.output ∧
      wordsAt d.mem (addr+off) (xs.map (Source.value s.mem)) ∧ ∀i,i < addr+off ∨ addr+off+xs.length ≤ i → d.mem i=s.mem i := by
  induction xs generalizing off s with
  | nil=>exact ⟨s,.skip _,rfl,rfl,by intro j h;simp at h,fun _ _=>rfl⟩
  | cons x xs ih=>
    have H:=fits x (List.mem_cons_self)
    let v:=x.value s.mem
    let u:=s.put (addr+off) v
    have read : x.expr.small R s.mem ∧ x.expr.eval s.mem=v := by
      cases x with
      | constant n=>exact ⟨H,rfl⟩
      | register i=>exact ⟨little H.1 H.2,rfl⟩
    have add : (reg r+Expr.lit off).eval s.mem=addr+off := by change s.mem r+off=_;rw [atR]
    have room : (reg r+Expr.lit off).small R s.mem := ⟨little rank (by omega),by change off < R;omega⟩
    have run : BEval R (.store (reg r+Expr.lit off) x.expr) s 1 u := by
      have move : BEval R (.store (reg r+Expr.lit off) x.expr) s 1 (s.put ((reg r+Expr.lit off).eval s.mem) (x.expr.eval s.mem)) :=
        .store room (Or.inr (by rw [add];omega)) read.1
      rwa [add,read.2] at move
    have regs (i : ℕ) (tiny : i < 64) : u.mem i=s.mem i := keepReg _ _ _ _ (by omega)
    have fitsTail (e : Source) (member : e∈xs) : srcOK R u.mem e ∧ e.value u.mem=e.value s.mem := by
      have safe:=fits e (List.mem_cons_of_mem _ member)
      cases e with
      | constant n=>exact ⟨safe,rfl⟩
      | register i=>exact ⟨⟨safe.1,(regs i safe.1).trans_lt safe.2⟩,regs i safe.1⟩
    have values : xs.map (Source.value u.mem)=xs.map (Source.value s.mem) := List.map_congr_left (fun e h=>(fitsTail e h).2)
    obtain ⟨d,endRun,di,doo,data,frame⟩:=ih (off+1) u ((regs _ rank).trans atR) (by simp at size;omega) (fun e h=>(fitsTail e h).1)
    have total : BEval R (fields r off (x::xs)) s (1+xs.length) d := .seq run endRun
    refine ⟨d,by simpa only [List.length_cons,Nat.add_comm] using total,di,doo,?_,?_⟩
    · intro j bound;cases j with
      | zero=>exact (frame _ (Or.inl (by omega))).trans (by simp [u,NatState.put,v])
      | succ j=>
        rw [values] at data
        have hj : j < (xs.map (Source.value s.mem)).length := by simp at bound ⊢;omega
        have atJ:=data j hj
        exact (congrArg d.mem (by omega : addr+off+(j+1)=addr+(off+1)+j)).trans atJ
    · intro i outside;simp only [List.length_cons] at outside
      exact (frame i (by omega)).trans (keepReg _ _ _ _ (by omega))
private theorem rowsOff (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (by have z : s < 2^s := Nat.lt_two_pow_self;omega)
private theorem scale_facts (b power k s : ℕ) (size : 2 ≤ s) (kfit : k ≤ s) :
    let U:=arenaSize b power s;let d:=rounds b s;let M:=rectangleBase U (levels b s)
    256+60*(b+16)*s ≤ U ∧ 1 ≤ U ∧ k ≤ U ∧ s+3 ≤ U ∧ 3*(b+16) ≤ U ∧ 60*(b+16) ≤ U ∧
    firstSource b s ≤ U ∧ 2^Nat.clog 2 s ≤ 2*s ∧
    sidePlane U d+34*U ≤ 2*M ∧ M ≥ 70*U := by
  let U:=arenaSize b power s;let d:=rounds b s;let M:=rectangleBase U (levels b s)
  have f : 0 < (s+3)^power := by positivity
  have lu : 256+60*(b+16)*s ≤ U := by
    exact Nat.le_mul_of_pos_right _ f
  have lu2 : 256+60*((b+16)*s) ≤ U := by simpa only [Nat.mul_assoc] using lu
  have log:=rowsOff s
  have logpos:=Nat.clog_pos (b:=2) (by decide) (by omega : 1 < s)
  have pred : 2 ^ (Nat.clog 2 s-1) < s := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  have inc : Nat.clog 2 s=(Nat.clog 2 s-1)+1 := by omega
  have pw : 2^Nat.clog 2 s ≤ 2*s := by rw [inc,pow_succ];omega
  have scaleDepth : (b+16)*Nat.clog 2 s ≤ (b+16)*s := Nat.mul_le_mul_left _ log
  have lower : (b+16) ≤ (b+16)*s := Nat.le_mul_of_pos_right _ (by omega)
  have sLow : s ≤ (b+16)*s := Nat.le_mul_of_pos_left _ (by omega)
  have lowPow : (b+16)*s ≤ U := by omega
  have base : firstSource b s ≤ U := by unfold firstSource directory levels rounds;omega
  have combination : sidePlane U d+34*U ≤ 2*M ∧ 70*U ≤ M := by
    dsimp [sidePlane,M,rectangleBase,levels,d];constructor <;> nlinarith only [Nat.zero_le (U*rounds b s)]
  exact ⟨lu,by omega,by omega,by omega,by omega,by omega,base,pw,combination⟩

private theorem log_rounds (R scale f : ℕ) (n : ℕ) (s : NatState) (stop : n+f=Nat.clog 2 scale)
    (value : s.mem 1=scale) (pow : s.mem 2=2^n) (digit : s.mem 3=n) (cap : scale+2 < R) (enough : 2^Nat.clog 2 scale < R) :
    ∃ d,BEval R logLoop s (3*f+1) d ∧ d.mem 2=2^Nat.clog 2 scale ∧ d.mem 3=Nat.clog 2 scale ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠2 → j≠3 → d.mem j=s.mem j := by
  induction f generalizing n s with
  | zero=>
    have eq : n=Nat.clog 2 scale := by omega
    have powEnd : s.mem 2=2^Nat.clog 2 scale := pow.trans (congrArg (fun x : ℕ=>2^x) eq)
    have digitEnd:=digit.trans eq
    have cutoff:=Nat.le_pow_clog (b:=2) (by decide) scale
    have test : (reg 1).eval s.mem ≤ (reg 2).eval s.mem := by change s.mem 1 ≤ s.mem 2;omega
    exact ⟨s,.stop ⟨little (by decide) (by omega),little (by decide) (by omega)⟩ test,powEnd,digitEnd,rfl,rfl,fun _ _ _=>rfl⟩
  | succ f ih=>
    have logSmall:=rowsOff scale
    have act : 2^n < scale := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have test : (reg 2).eval s.mem < (reg 1).eval s.mem := by change s.mem 2 < s.mem 1;omega
    let x:=s.put 2 (2^(n+1));let y:=x.put 3 (n+1)
    have t1 : BEval R (.set 2 (reg 2*2)) s 1 x :=
      setting ⟨little (by decide) (by omega),by change 2 < R;omega⟩ (by change s.mem 2*2=_;rw [pow,pow_succ])
    have old3 : x.mem 3=n := (keepReg _ _ _ _ (by decide)).trans digit
    have t2 : BEval R (.set 3 (reg 3+1)) x 1 y :=
      setting ⟨little (by decide) (by omega),by change 1 < R;omega⟩ (by change x.mem 3+1=_;rw [old3])
    have body : BEval R doubleStep s 2 y := .seq t1 (.seq t2 (.skip _))
    have unchanged (j : ℕ) (a : j≠2) (b : j≠3) : y.mem j=s.mem j := (keepReg _ _ _ _ b).trans (keepReg _ _ _ _ a)
    obtain ⟨d,work,endPow,endDigit,inp,out,frame⟩:=ih (n+1) y (by omega) ((unchanged _ (by decide) (by decide)).trans value)
      (by simp [y,x,NatState.put]) (by simp [y,NatState.put])
    have both : BEval R logLoop s (1+2+(3*f+1)) d := .more ⟨little (by decide) (by omega),little (by decide) (by omega)⟩ test body work
    exact ⟨d,by simpa only [show 1+2+(3*f+1)=3*(f+1)+1 by omega] using both,endPow,endDigit,inp,out,
      fun j a b=>(frame j a b).trans (unchanged j a b)⟩

private theorem scale_steps (R n radix v : ℕ) (s : NatState) (reg6 : s.mem 6=v) (reg7 : s.mem 7=radix)
    (pos : 1 ≤ radix) (fit : radix < R) (outfit : v*radix^n < R) :
    ∃ d,BEval R (repeatScale n) s n d ∧ d.mem 6=v*radix^n ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠6 → d.mem j=s.mem j := by
  induction n generalizing v s with
  | zero=>exact ⟨s,.skip _,by simpa using reg6,rfl,rfl,fun _ _=>rfl⟩
  | succ n ih=>
    have mult : v*radix^(n+1)=v*radix*radix^n := by rw [pow_succ];ac_rfl
    have positive : 0 < radix^n := by positivity
    have oldSmall : v ≤ v*radix^(n+1) := Nat.le_mul_of_pos_right _ (by positivity)
    let u:=s.put 6 (v*radix)
    have action : BEval R (.set 6 (reg 6*reg 7)) s 1 u :=
      setting ⟨little (by decide) (by omega),little (by decide) (by omega)⟩ (by change s.mem 6*s.mem 7=_;rw [reg6,reg7])
    obtain ⟨d,loop,final,di,doo,frame⟩:=ih (v*radix) u (by simp [u,NatState.put]) ((keepReg _ _ _ _ (by decide)).trans reg7) (mult ▸ outfit)
    have all : BEval R (repeatScale (n+1)) s (1+n) d := .seq action loop
    exact ⟨d,by simpa only [Nat.add_comm 1 n] using all,final.trans mult.symm,di,doo,fun j ex=>(frame _ ex).trans (keepReg _ _ _ _ ex)⟩

private theorem pairData {m : ℕ→ℕ} (U j : ℕ) (data : wordsAt m (directory+10*j) ((emptyRun U).words++(emptyHalf U j).words)) :
    rowAt m directory (2*j) (emptyRun U) ∧ rowAt m directory (2*j+1) (emptyHalf U j) := by
  constructor
  · intro i
    have hi:=i.isLt
    have rd:=data i (by simp [emptyRun,emptyHalf,PassRow.words];omega)
    have e : rowAddress directory (2*j)+i=directory+10*j+i := by unfold rowAddress;omega
    rw [e,rd];fin_cases i <;> rfl
  · intro i
    have hi:=i.isLt
    have rd:=data (5+i) (by simp [emptyRun,emptyHalf,PassRow.words];omega)
    have e : rowAddress directory (2*j+1)+i=directory+10*j+(5+i) := by unfold rowAddress;omega
    rw [e,rd];fin_cases i <;> rfl

private theorem fill_pairs (R U total f : ℕ) (j : ℕ) (s : NatState) (remaining : j+f=total)
    (regs : s.mem 4=total ∧ s.mem 6=U ∧ s.mem 10=directory+10*j ∧ s.mem 11=j ∧ s.mem 12=sidePlane U j ∧ s.mem 13=2*U ∧ s.mem 14=34*U)
    (fit : directory+10*total+10 < R ∧ sidePlane U total+34*U+1 < R ∧ 1 ≤ U) :
    ∃d,BEval R rowLoop s (14*f+1) d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀i,j ≤ i → i < total → rowAt d.mem directory (2*i) (emptyRun U) ∧ rowAt d.mem directory (2*i+1) (emptyHalf U i)) ∧
      ∀i,(i < 10 ∨ 12 < i) → (i < directory+10*j ∨ directory+10*total ≤ i) → d.mem i=s.mem i := by
  obtain ⟨r4,r6,r10,r11,r12,r13,r14⟩:=regs
  have H (v : ℕ) (le : v ≤ total) : sidePlane U v ≤ sidePlane U total := Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  have bound:=H j (by omega)
  have size : 128 ≤ directory := by decide
  have v0 : 0 < R := by omega
  induction f generalizing j s with
  | zero=>
    have eq : j=total := by omega
    have test : (reg 4).eval s.mem ≤ (reg 11).eval s.mem := by change s.mem 4 ≤ s.mem 11;omega
    exact ⟨s,.stop ⟨little (by decide) (by omega),little (by decide) (by omega)⟩ test,rfl,rfl,fun i l h=>by omega,fun _ _ _=>rfl⟩
  | succ f ih=>
    have test : (reg 11).eval s.mem < (reg 4).eval s.mem := by change s.mem 11 < s.mem 4;omega
    have data : ∀x∈initPair,srcOK R s.mem x := by
      intro x hx;simp only [initPair,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact v0 | exact ⟨by decide,by omega⟩ | change 1 < R;omega
    obtain ⟨u,store,ui,uo,cells,uf⟩:=fields_run R 10 0 (directory+10*j) initPair s (by decide) r10 (by omega)
      (by change directory+10*j+0+10 < R;omega) data
    have read (i : ℕ) (low : i < 64) : u.mem i=s.mem i := uf i (Or.inl (by omega))
    have x10:=(read 10 (by decide)).trans r10;have x11:=(read 11 (by decide)).trans r11
    have x12:=(read 12 (by decide)).trans r12;have x13:=(read 13 (by decide)).trans r13
    let p:=u.put 10 (directory+10*(j+1));let t:=p.put 12 (sidePlane U (j+1));let v:=t.put 11 (j+1)
    have step1 : BEval R (.set 10 (reg 10+10)) u 1 p := setting ⟨little (by decide) (by omega),by change 10 < R;omega⟩ (by change u.mem 10+10=_;omega)
    have p12 : p.mem 12=sidePlane U j := (keepReg _ _ _ _ (by decide)).trans x12
    have p13 : p.mem 13=2*U := (keepReg _ _ _ _ (by decide)).trans x13
    have step2 : BEval R (.set 12 (reg 12+reg 13)) p 1 t := setting ⟨little (by decide) (by omega),little (by decide) (by omega)⟩
      (by change p.mem 12+p.mem 13=_;rw [p12,p13];unfold sidePlane;ring)
    have t11 : t.mem 11=j := (keepReg _ _ _ _ (by decide)).trans ((keepReg _ _ _ _ (by decide)).trans x11)
    have step3 : BEval R (.set 11 (reg 11+1)) t 1 v := setting ⟨little (by decide) (by omega),by change 1 < R;omega⟩ (by change t.mem 11+1=_;rw [t11])
    have next : BEval R advance u 3 v := .seq step1 (.seq step2 (.seq step3 (.skip _)))
    have body : BEval R pairBody s 13 v := .seq store next
    have keep (i : ℕ) (clear : i < 10 ∨ 12 < i) : v.mem i=u.mem i := (keepReg _ _ _ _ (by omega)).trans
      ((keepReg _ _ _ _ (by omega)).trans (keepReg _ _ _ _ (by omega)))
    have pair : wordsAt u.mem (directory+10*j) ((emptyRun U).words++(emptyHalf U j).words) := by
      simpa [initPair,Source.value,r6,r12,r14,emptyRun,emptyHalf,PassRow.words,runCompanion,halfCompanion] using cells
    have nextJ : j+1+f=total := by omega
    obtain ⟨d,loop,di,doo,rows,frame⟩:=ih (j+1) v nextJ
      ((keep 4 (by decide)).trans ((read 4 (by decide)).trans r4)) ((keep 6 (by decide)).trans ((read 6 (by decide)).trans r6))
      (by simp [v,t,p,NatState.put]) (by simp [v,NatState.put]) (by simp [v,t,NatState.put]) ((keep 13 (by decide)).trans x13)
      ((keep 14 (by decide)).trans ((read 14 (by decide)).trans r14)) (H (j+1) (by omega))
    have all : BEval R rowLoop s (1+13+(14*f+1)) d := .more ⟨little (by decide) (by omega),little (by decide) (by omega)⟩ test body loop
    refine ⟨d,by simpa only [show 1+13+(14*f+1)=14*(f+1)+1 by omega] using all,di.trans ui,doo.trans uo,?_,?_⟩
    · intro i low high;by_cases eq : i=j
      · subst i;apply pairData U j;intro z hz
        have sz : z < 10 := hz
        have past : directory+10*j+z < directory+10*(j+1) := by omega
        exact (frame _ (Or.inr (by omega)) (Or.inl past)).trans ((keep _ (Or.inr (by omega))).trans (pair z hz))
      · exact rows i (by omega) high
    · intro i no exterior;exact (frame i no (by omega)).trans ((keep _ no).trans (uf i (by change i < directory+10*j+0 ∨ directory+10*j+0+10 ≤ i;omega)))

private theorem first_calc (R b scale C : ℕ) (s : NatState) (p1 : s.mem 1=scale) (lg : s.mem 3=Nat.clog 2 scale)
    (_bound : 256+60*(b+16)*scale ≤ C) (constants : 256 < R ∧ 60*(b+16) < R ∧ scale+3 < R ∧ Nat.clog 2 scale < R ∧ levels b scale < R ∧ C < R) :
    let d:=setAllState (arithmetic b) s
    BEval R (setAll (arithmetic b)) s 4 d ∧ d.mem 4=rounds b scale ∧ d.mem 5=levels b scale ∧
      d.mem 6=256+60*(b+16)*scale ∧ d.mem 7=scale+3 := by
  let z1:=s.put 4 (rounds b scale);let z2:=z1.put 5 (levels b scale);let z3:=z2.put 6 (256+60*(b+16)*scale);let z4:=z3.put 7 (scale+3)
  have ex1 : (Expr.lit (3*(b+16))*reg 3).eval s.mem=rounds b scale := by change 3*(b+16)*s.mem 3=_;rw [lg];unfold rounds;ring
  have r1 : BEval R (.set 4 (Expr.lit (3*(b+16))*reg 3)) s 1 z1 := setting ⟨by change 3*(b+16) < R;omega,little (by decide) (by omega)⟩ ex1
  have z14 : z1.mem 4=rounds b scale := by simp [z1,NatState.put]
  have rd : rounds b scale < R := by have v:=constants.2.2.2.2.1;unfold levels at v;omega
  have ex2 : (2*reg 4).eval z1.mem=levels b scale := by change 2*z1.mem 4=_;rw [z14];rfl
  have r2 : BEval R (.set 5 (2*reg 4)) z1 1 z2 := setting ⟨by change 2 < R;omega,little (by decide) (by omega)⟩ ex2
  have z21 : z2.mem 1=scale := by simpa [z1,z2,NatState.put] using p1
  have ex3 : (256+Expr.lit (60*(b+16))*reg 1).eval z2.mem=256+60*(b+16)*scale := by change 256+60*(b+16)*z2.mem 1=_;rw [z21]
  have r3 : BEval R (.set 6 (256+Expr.lit (60*(b+16))*reg 1)) z2 1 z3 := setting
    ⟨by change 256 < R;omega,by change 60*(b+16) < R;omega,little (by decide) (by omega)⟩ ex3
  have z31 : z3.mem 1=scale := by simpa [z3,NatState.put] using z21
  have ex4 : (reg 1+3).eval z3.mem=scale+3 := by change z3.mem 1+3=_;rw [z31]
  have r4 : BEval R (.set 7 (reg 1+3)) z3 1 z4 := setting ⟨little (by decide) (by omega),by change 3 < R;omega⟩ ex4
  have eval : setAllState (arithmetic b) s=z4 := by
    change setAllState _ (s.put 4 _)=_
    rw [ex1]
    change setAllState _ (z1.put 5 _)=_
    rw [ex2]
    change setAllState _ (z2.put 6 _)=_
    rw [ex3]
    change z3.put 7 _=_
    rw [ex4]
  rw [eval]
  exact ⟨.seq r1 (.seq r2 (.seq r3 (.seq r4 (.skip _)))),by simp [z4,z3,z2,z1,NatState.put],by simp [z4,z3,z2,NatState.put],by simp [z4,z3,NatState.put],by simp [z4,NatState.put]⟩

private theorem arena_regs (R U n : ℕ) (s : NatState) (r5 : s.mem 5=n) (r6 : s.mem 6=U) (lim : 256 < R ∧ n < R ∧ 70*U < R) :
    let d:=setAllState firstRegs s
    BEval R (setAll firstRegs) s 7 d ∧ d.mem 8=192+5*n ∧ d.mem 9=header ∧ d.mem 10=directory ∧ d.mem 11=0 ∧
      d.mem 12=70*U ∧ d.mem 13=2*U ∧ d.mem 14=34*U := by
  have fit : fitsSet R firstRegs s := by
    dsimp [firstRegs,fitsSet,Expr.small,Expr.eval,NatState.put,Outside,header,directory]
    simp only [Function.update_of_ne (by decide : (6:ℕ)≠8),Function.update_of_ne (by decide : (6:ℕ)≠9),
      Function.update_of_ne (by decide : (6:ℕ)≠10),Function.update_of_ne (by decide : (6:ℕ)≠11),Function.update_of_ne (by decide : (6:ℕ)≠12),
      Function.update_of_ne (by decide : (6:ℕ)≠13),r5,r6]
    (repeat' apply And.intro) <;> first | trivial | omega
  have ex:=assign_run R firstRegs s fit
  refine ⟨ex,?_⟩
  simp [firstRegs,setAllState,Expr.eval,NatState.put,r5,r6,RangeTree.RAM.Op.nat]

private theorem init_run (b power k scale R : ℕ) (s : NatState) (tail : List ℕ) (given : s.input=k::scale::tail)
    (size : 2 ≤ scale) (kfit : k ≤ scale) (cap : 2*rectangleBase (arenaSize b power scale) (levels b scale)+100 < R) :
    ∃ ticks d,BEval R (initProgram b power) s ticks d ∧ ticks ≤ initTicks b power scale ∧ Initialized b power k scale s d := by
  let U:=arenaSize b power scale
  let N:=rounds b scale
  let M:=rectangleBase U (levels b scale)
  have ⟨firstBound,uPos,kbound,sbound,b3,b60,beginFit,powFit,endSide,margin⟩:=scale_facts b power k scale size kfit
  change firstSource b scale ≤ U at beginFit
  change sidePlane U N+34*U ≤ 2*M at endSide;change 70*U ≤ M at margin;change 2*M+100 < R at cap
  have rung : levels b scale < R := by have t:=beginFit;unfold firstSource directory at t;omega
  have ub : U < R := by omega
  have stepslog:=rowsOff scale
  let a : NatState:={s.put 0 k with input:=scale::tail};let e : NatState:={a.put 1 scale with input:=tail}
  have rd1 : BEval R (.read 0) s 1 a := .read given (by omega)
  have rd2 : BEval R (.read 1) a 1 e := .read rfl (by omega)
  let c:=setAllState [(2,1),(3,0)] e
  have nums : BEval R (setAll [(2,1),(3,0)]) e 2 c := assign_run _ _ _ ⟨by change 1 < R;omega,by change 0 < R;omega,trivial⟩
  have c0 : c.mem 0=k := by simp [c,setAllState,e,a,Expr.eval,NatState.put]
  have c1 : c.mem 1=scale := by simp [c,setAllState,e,Expr.eval,NatState.put]
  obtain ⟨g,logRun,powLg,clog,gi,go,gfrm⟩:=log_rounds R scale (Nat.clog 2 scale) 0 c (by omega) c1 (by simp [c,setAllState,Expr.eval,NatState.put])
    (by simp [c,setAllState,Expr.eval,NatState.put]) (by omega) (by omega)
  let h:=setAllState (arithmetic b) g
  obtain ⟨arith,h4,h5,h6,h7⟩:=first_calc R b scale U g ((gfrm 1 (by decide) (by decide)).trans c1) clog firstBound
    ⟨by omega,by omega,by omega,by omega,rung,ub⟩
  obtain ⟨hi,ho,hframe⟩:=assign_frame (arithmetic b) g
  obtain ⟨u,scaled,u6,ui,uo,uf⟩:=scale_steps R power (scale+3) (256+60*(b+16)*scale) h h6 h7 (by omega) (by omega) ub
  have up5 : u.mem 5=levels b scale := (uf 5 (by decide)).trans h5
  let v:=setAllState firstRegs u
  obtain ⟨coords,v8,v9,v10,v11,v12,v13,v14⟩:=arena_regs R U (levels b scale) u up5 u6 ⟨by omega,rung,by omega⟩
  obtain ⟨vi,vo,vframe⟩:=assign_frame firstRegs u
  have lowRegs (j : ℕ) (hj : j < 8) : v.mem j=u.mem j := vframe j (by simp [firstRegs];omega)
  have v0 : v.mem 0=k := (lowRegs _ (by decide)).trans ((uf _ (by decide)).trans ((hframe _ (by simp [arithmetic])).trans ((gfrm _ (by decide) (by decide)).trans c0)))
  have v1 : v.mem 1=scale := (lowRegs _ (by decide)).trans ((uf _ (by decide)).trans ((hframe _ (by simp [arithmetic])).trans ((gfrm _ (by decide) (by decide)).trans c1)))
  have v4 : v.mem 4=N := (lowRegs _ (by decide)).trans ((uf _ (by decide)).trans h4)
  have v5:=(lowRegs 5 (by decide)).trans up5
  have v6 : v.mem 6=U := (lowRegs 6 (by decide)).trans u6
  have sourceEq : 192+5*levels b scale=firstSource b scale := by unfold firstSource directory;omega
  have vEight : v.mem 8=firstSource b scale := v8.trans sourceEq
  have allFit : ∀x∈initHeader,srcOK R v.mem x := by
    intro x hx;simp only [initHeader,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact ⟨by decide,by omega⟩ | change directory < R;unfold directory;omega | change 0 < R;omega
  obtain ⟨z,install,zi,zo,headData,zfrm⟩:=fields_run R 9 0 header initHeader v (by decide) v9 (by decide) (by change 128+0+13 < R;omega) allFit
  have lowZ (j : ℕ) (small : j < 64) : z.mem j=v.mem j := zfrm j (Or.inl (by unfold header;omega))
  have finalHead : headerAt z.mem b power k scale := by
    intro j;have size:=j.isLt
    have read:=headData j (by change j.val < 13;omega)
    simp only [initHeader,List.map_cons,List.map_nil,Source.value,v0,v1,v5,v6,vEight,Nat.add_zero] at read
    fin_cases j <;> exact read
  have tailBounds : directory+10*N+10 < R ∧ sidePlane U N+34*U+1 < R ∧ 1 ≤ U := by
    have t:=beginFit;change directory+5*(2*N)+32 ≤ U at t
    omega
  obtain ⟨d,rows,di,doo,outputRows,dframe⟩:=fill_pairs R U N N 0 z (by omega)
    ⟨(lowZ _ (by decide)).trans v4,(lowZ _ (by decide)).trans v6,by simpa using (lowZ _ (by decide)).trans v10,(lowZ _ (by decide)).trans v11,
      by simpa [sidePlane] using (lowZ _ (by decide)).trans v12,(lowZ _ (by decide)).trans v13,(lowZ _ (by decide)).trans v14⟩ tailBounds
  have total : BEval R (initProgram b power) s (1+(1+(2+((3*Nat.clog 2 scale+1)+(4+(power+(7+(13+(14*N+1))))))))) d :=
    .seq rd1 (.seq rd2 (.seq nums (.seq logRun (.seq arith (.seq scaled (.seq coords (.seq install rows)))))))
  refine ⟨_,d,total,?_,?_,?_,?_,fun j bound=>outputRows j (by omega) bound,?_⟩
  · unfold initTicks;change _ ≤ 4*Nat.clog 2 scale+14*N+power+32;omega
  · have initDrop : s.input.drop 2=tail := by rw [given];rfl
    rw [initDrop];exact di.trans (zi.trans (vi.trans (ui.trans (hi.trans gi))))
  · exact doo.trans (zo.trans (vo.trans (uo.trans (ho.trans go))))
  · intro j;have sz:=j.isLt
    exact (dframe _ (Or.inr (by unfold header;omega)) (Or.inl (by unfold header directory;omega))).trans (finalHead j)
  · intro j _ big avoidH avoidD
    have scan : d.mem j=z.mem j := dframe _ (by omega) (by change j < directory ∨ directory+5*(2*N) ≤ j at avoidD;omega)
    have headerOK : z.mem j=v.mem j := zfrm _ (by change j < header+0 ∨ header+0+13 ≤ j;omega)
    have hf := hframe j (by simp [arithmetic];omega);have vf:=vframe j (by simp [firstRegs];omega)
    have c0 : c.mem j=s.mem j := by simp [c,setAllState,e,a,NatState.put,Function.update_of_ne,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega]
    exact scan.trans (headerOK.trans (vf.trans ((uf _ (by omega)).trans (hf.trans ((gfrm _ (by omega) (by omega)).trans c0)))))

private theorem init_room (b p : ℕ) : (initProgram b p).room := by
  have rep : (repeatScale p).room := by
    induction p with
    | zero=>trivial
    | succ p ih=>exact ⟨⟨by decide,by decide⟩,ih⟩
  unfold initProgram
  refine ⟨by change 0 < 64;decide,by change 1 < 64;decide,?_,?_,?_,rep,?_,?_,?_⟩
  all_goals dsimp [rowLoop,pairBody,logLoop,doubleStep,advance,setAll,arithmetic,firstRegs,initPair,initHeader,fields,Source.expr,Cmd.room,Expr.need]
  all_goals (repeat' apply And.intro) <;> first | trivial | decide

private def supported {w} (c : Config w) := ∀ j,c.mem j≠0 → j∈c.written
private theorem step_cells {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (old : supported c) :
    supported (step P ω c) ∧ (step P ω c).written.card ≤ c.written.card+1 := by
  have unchanged {z : Config w} (m : z.mem=c.mem) (w : z.written=c.written) : supported z ∧ z.written.card ≤ c.written.card+1 := by
    unfold supported at *;rw [m,w];exact ⟨old,by omega⟩
  have changed {z : Config w} (p : ℕ) (v : BitVec w) (m : z.mem=Function.update c.mem p v) (w : z.written=insert p c.written) :
      supported z ∧ z.written.card ≤ c.written.card+1 := by
    unfold supported;rw [m,w];refine ⟨?_,Finset.card_insert_le ..⟩
    intro j nonzero;by_cases eq : j=p
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · rw [Function.update_of_ne eq] at nonzero;exact Finset.mem_insert_of_mem (old j nonzero)
  unfold step
  cases h : P[c.pc]? with
  | none=>exact unchanged rfl rfl
  | some ins=>
    cases ins
    all_goals first | exact unchanged rfl rfl | exact changed _ _ rfl rfl | skip
    all_goals (try dsimp only); split <;> first | exact unchanged rfl rfl | exact changed _ _ rfl rfl
private theorem from_empty_cells {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (input : List ℕ) (t : ℕ) :
    ∃ n : ℕ,usedCells (run P ω (initConfig w input) t)=(n:ℕ∞) ∧ n ≤ t := by
  classical
  have reached : supported (run P ω (initConfig w input) t) ∧ (run P ω (initConfig w input) t).written.card ≤ t := by
    induction t with
    | zero=>exact ⟨fun _ h=>False.elim (h rfl),by rfl⟩
    | succ t ih=>
      change supported ((step P ω)^[t+1] (initConfig w input)) ∧ ((step P ω)^[t+1] (initConfig w input)).written.card ≤ t+1
      rw [Function.iterate_succ_apply'];obtain ⟨a,b⟩:=step_cells P ω _ ih.1;exact ⟨a,b.trans (Nat.add_le_add_right ih.2 _)⟩
  let c:=run P ω (initConfig w input) t
  let S:=c.written.filter (fun j=>c.mem j≠0)
  have ext : {j | c.mem j≠0}=(↑S : Set ℕ) := by
    ext j;change c.mem j≠0 ↔ j∈S;simp only [S,Finset.mem_filter];exact ⟨fun h=>⟨reached.1 j h,h⟩,And.right⟩
  exact ⟨S.card,by change {j | c.mem j≠0}.encard=_;rw [ext,Set.encard_coe_eq_coe_finsetCard],(Finset.card_filter_le ..).trans reached.2⟩

private theorem lin_ticks (b p s : ℕ) (pos : 1 ≤ s) :
    initTicks b p s ≤ (4+42*(b+16)+p+32)*s := by
  have log:=rowsOff s
  have major:=Nat.mul_le_mul_left (b+16) log
  have extra : p+32 ≤ (p+32)*s := Nat.le_mul_of_pos_right _ pos
  unfold initTicks rounds;nlinarith only [log,major,extra]

private def exponent (b p : ℕ) := p+2+Nat.clog 2 (2*(72+12*(b+16))*(256+60*(b+16))+101)
private theorem width_room (b p s : ℕ) (size : 2 ≤ s) :
    let E:=exponent b p;let σ:=(s+3)^E
    2*rectangleBase (arenaSize b p s) (levels b s)+100 < cap σ ∧ Nat.clog 2 (σ+3) ≤ (E+1)*Nat.clog 2 (s+3) := by
  let x:=s+3;let A:=256+60*(b+16);let D:=72+12*(b+16);let C:=2*D*A+101
  let E:=p+2+Nat.clog 2 C
  have xp : 2 ≤ x := by dsimp [x];omega
  have log:=rowsOff s
  have B : 256+60*(b+16)*s ≤ A*x := by dsimp [A,x];nlinarith only [Nat.zero_le b,Nat.zero_le s]
  have H := Nat.mul_le_mul_left (b+16) log
  have hh : 72+2*levels b s ≤ D*x := by unfold levels rounds;dsimp [D,x];nlinarith only [H,Nat.zero_le b,Nat.zero_le s]
  have M : rectangleBase (arenaSize b p s) (levels b s) ≤ D*A*x^(p+2) := calc
    _ ≤ (D*x)*(A*x*x^p) := Nat.mul_le_mul hh (Nat.mul_le_mul_right _ B)
    _ = D*A*x^(p+2) := by rw [pow_add];ring
  have cbox : C ≤ x^Nat.clog 2 C := (Nat.le_pow_clog (by decide) C).trans (Nat.pow_le_pow_left xp _)
  have baseline : 1 ≤ x^(p+2) := Nat.one_le_pow _ _ (by omega)
  have σbig : 2*rectangleBase (arenaSize b p s) (levels b s)+100 < x^E := calc
    _ < C*x^(p+2) := by dsimp [C];nlinarith only [M,baseline]
    _ ≤ x^E := by change C*x^(p+2) ≤ x^((p+2)+Nat.clog 2 C);rw [pow_add x (p+2),Nat.mul_comm (x^(p+2))];exact Nat.mul_le_mul_right _ cbox
  have capBig : x^E ≤ cap (x^E) := (Nat.le_add_right (x^E) 3).trans (Nat.le_self_pow (by decide) (x^E+3))
  change 2*rectangleBase (arenaSize b p s) (levels b s)+100 < cap (x^E) ∧ Nat.clog 2 (x^E+3) ≤ (E+1)*Nat.clog 2 x
  refine ⟨σbig.trans_le capBig,(Nat.clog_le_iff_le_pow (by decide)).mpr ?_⟩
  have positive : 1 ≤ x^E := Nat.one_le_pow _ _ (by omega)
  have x5 : 5 ≤ x := by dsimp [x];omega
  calc x^E+3 ≤ x^(E+1) := by rw [pow_succ];nlinarith only [positive,x5]
       _ ≤ (2^Nat.clog 2 x)^(E+1) := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) x) _
       _ = 2^((E+1)*Nat.clog 2 x) := by rw [←pow_mul,Nat.mul_comm]

private theorem finished_time {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n : ℕ)
    (last : IsCompleted P (run P ω c n)) (first : ∀j,j < n → ¬IsCompleted P (run P ω c j)) :
    DynBrooks.time P ω c=n ∧ complete P ω c=some (run P ω c n) := by
  classical
  have found : ∃j,IsCompleted P (run P ω c j) := ⟨n,last⟩
  have equal : Nat.find found=n := (Nat.find_eq_iff found).mpr ⟨last,first⟩
  constructor
  · apply le_antisymm
    · exact (iInf_le_of_le n (iInf_le_of_le last le_rfl))
    · apply le_iInf;intro j;apply le_iInf;intro ended
      exact ENat.natCast_le_natCast.mpr (by by_contra h;exact first j (by omega) ended)
  · simp [complete,found,equal]

private theorem init_physical (b p k scale σ w : ℕ) (P : Program) (ω : ℕ→BitVec w) (size : 2 ≤ scale) (kfit : k ≤ scale)
    (capEnough : 2*rectangleBase (arenaSize b p scale) (levels b scale)+100 < cap σ)
    (width : 8*((initProgram b p).degree+1)*Nat.clog 2 (σ+3) ≤ w)
    (link : At P 0 ((initProgram b p).emit.code 0)) (entry : ∃ reg,P[(initProgram b p).emit.size]?=some (.read reg)) :
    ∃ ns,ns ≤ ((initProgram b p).emit.size+2)*initTicks b p scale ∧ let c:=initConfig w [k,scale];let z:=run P ω c ns
      complete P ω c=some z ∧ DynBrooks.time P ω c=(ns:ℕ∞) ∧ Initialized b p k scale (FixedScaleController.observe c) (FixedScaleController.observe z) ∧
        ∀j ≤ ns,(run P ω c j).coinPos=c.coinPos := by
  let c:=initConfig w [k,scale]
  let s:=FixedScaleController.observe c
  obtain ⟨k',d,work,cost,out⟩:=init_run b p k scale (cap σ) s [] rfl size kfit capEnough
  have matchIn : Matches s (view c) := ⟨fun _ _=>rfl,rfl,rfl⟩
  obtain ⟨n,nt,done,matchOut,range,coins⟩:=native_command_link _ (init_room b p) σ w width s d k' work P ω 0 c rfl link matchIn
  let z:=run P ω c n
  obtain ⟨drop,same,head,rows,frame⟩:=out
  have pc : z.pc=(initProgram b p).emit.size := by simpa using done
  have ending : IsCompleted P z := ⟨by rw [pc];exact entry,matchOut.input.trans drop⟩
  have doneTime:=finished_time P ω c n ending (fun i hi=>(range i hi).2.2)
  refine ⟨n,nt.trans (Nat.mul_le_mul_left _ cost),doneTime.2,doneTime.1,⟨matchOut.input.trans drop,matchOut.output.trans same,?_,?_,?_⟩,
    fun j h=>(coins j h).1⟩
  · intro j;exact (matchOut.mem _ (Or.inr (by unfold header;omega))).trans (head j)
  · intro j h;obtain ⟨l,r⟩:=rows j h
    exact ⟨fun i=>(matchOut.mem _ (Or.inr (by unfold rowAddress directory;omega))).trans (l i),
      fun i=>(matchOut.mem _ (Or.inr (by unfold rowAddress directory;omega))).trans (r i)⟩
  · intro j ext lb outH outD;exact (matchOut.mem j ext).trans (frame j ext lb outH outD)

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem append_code (b p : ℕ) (body : Program) :
    At (assemble b p body) 0 ((initProgram b p).emit.code 0) ∧ (assemble b p body)[(initProgram b p).emit.size]?=some (.read 0) := by
  constructor
  · intro j hj;unfold assemble;rw [Nat.zero_add,List.getElem?_append_left hj]
  · unfold assemble;rw [List.getElem?_append_right (by rw [blen]),blen,Nat.sub_self];rfl

theorem solution (b power : ℕ) :
    (initProgram b power).room ∧
    (∀ (k scale R : ℕ) (s : NatState) (tail : List ℕ),s.input=k::scale::tail → 2 ≤ scale → k ≤ scale →
      2*rectangleBase (arenaSize b power scale) (levels b scale)+100 < R →
      ∃ ticks d,BEval R (initProgram b power) s ticks d ∧ ticks ≤ initTicks b power scale ∧ Initialized b power k scale s d) ∧
    (∃ (d C : ℕ),0 < C ∧ ∀ (k scale w : ℕ),2 ≤ scale → k ≤ scale → d*Nat.clog 2 (scale+3) ≤ w →
      ∀ (body : DynBrooks.Program) (ω : ℕ→BitVec w) (ops : List (List ℕ)),let P:=assemble b power body
        WithinBounds P ω [k,scale] ops 0 ((C:ℝ)*scale) ((C:ℝ)*scale) ∧
        ∃ steps,steps ≤ C*scale ∧ let c:=initConfig w [k,scale];let z:=run P ω c steps
          complete P ω c=some z ∧ opTime P ω [k,scale] ops 0=(steps:ℕ∞) ∧
          Initialized b power k scale (FixedScaleController.observe c) (FixedScaleController.observe z) ∧
          ∀ j ≤ steps,(run P ω c j).coinPos=c.coinPos) := by
  let code:=initProgram b power
  let E:=exponent b power
  let d:=8*(code.degree+1)*(E+1)
  let A:=4+42*(b+16)+power+32
  let C:=(code.emit.size+2)*A
  refine ⟨init_room b power,fun k n R s xs=>init_run b power k n R s xs,⟨d,C,?_,?_⟩⟩
  · dsimp [C,A];positivity
  · intro k scale w large kfit width body ω ops
    let P:=assemble b power body
    let σ:=(scale+3)^E
    let c:=initConfig w [k,scale]
    have ⟨cap,clog⟩:=width_room b power scale large
    have generous : 8*(code.degree+1)*Nat.clog 2 (σ+3) ≤ w := calc
      _ ≤ 8*(code.degree+1)*((E+1)*Nat.clog 2 (scale+3)) := Nat.mul_le_mul_left _ clog
      _ = d*Nat.clog 2 (scale+3) := by dsimp [d];ring
      _ ≤ w := width
    have glued:=append_code b power body
    obtain ⟨steps,cost,committed,clock,info,coins⟩:=init_physical b power k scale σ w P ω large kfit cap generous glued.1 ⟨0,glued.2⟩
    have linear : steps ≤ C*scale := calc
      _ ≤ (code.emit.size+2)*initTicks b power scale := cost
      _ ≤ (code.emit.size+2)*(A*scale) := Nat.mul_le_mul_left _ (lin_ticks b power scale (by omega))
      _ = C*scale := by dsimp [C];ring
    have realBound : (steps:ℝ) ≤ (C:ℝ)*scale := by exact_mod_cast linear
    have bound : WithinBounds P ω [k,scale] ops 0 ((C:ℝ)*scale) ((C:ℝ)*scale) := by
      refine ⟨c,rfl,⟨steps,clock,realBound⟩,?_⟩
      intro j before
      rw [clock] at before
      obtain ⟨cells,cellsEq,howMany⟩:=from_empty_cells P ω [k,scale] j
      have noMore:=howMany.trans ((ENat.natCast_le_natCast.mp before).trans linear)
      exact ⟨cells,cellsEq,by exact_mod_cast noMore⟩
    exact ⟨bound,steps,linear,committed,clock,info,coins⟩
