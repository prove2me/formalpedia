-- Prove2me | solution 1 for DynApproxIdx.Main.native_signature_record_build
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:28:55.184826+00:00
-- url     : https://prove2.me/submissions/706e86cc-c719-43dd-bbd0-1488f808cd05

import Definitions.hex_07.hex_93.Def_DynApproxIdx_Main_SignatureArena
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynApproxIdx.Main NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM DynBrooks
open RangeTree.RAM.Expr (reg)
private theorem transferRead {p R} {m m' : ℕ → ℕ} (same : ∀ i, i<p → m' i=m i)
    (e : Expr) (ok : SafeRead p m e) (small : e.small R m) :
    e.eval m'=e.eval m ∧ SafeRead p m' e ∧ e.small R m' := by
  induction e with
  | lit => exact ⟨rfl,trivial,small⟩
  | reg r => exact ⟨same _ ok,ok,small.1,by simpa [same _ ok] using small.2⟩
  | load a ih =>
    obtain ⟨eq,read,fit⟩ := ih ok.1 small.1
    exact ⟨by simp [Expr.eval,eq,same _ ok.2],⟨read,eq ▸ ok.2⟩,fit,eq ▸ small.2.1,by simpa [eq,same _ ok.2] using small.2.2⟩
  | bin op a b ia ib =>
    have ⟨eq,ra,sa⟩ := ia ok.1 small.1
    have ⟨eb,rb,sb⟩ := ib ok.2 small.2
    exact ⟨by simp [Expr.eval,eq,eb],⟨ra,rb⟩,sa,sb⟩
private theorem fresh_cons (m : ℕ → ℕ) (p x : ℕ) (xs : List ℕ) (i : ℕ) :
    extend (Function.update m p x) (p+1) xs i=extend m p (x::xs) i := by
  by_cases small : i<p
  · simp [extend,show ¬ (p≤ i) by omega,show ¬ (p+1≤ i) by omega,Function.update_of_ne (by omega : i≠p)]
  by_cases eq : i=p
  · subst i;simp [extend]
  obtain ⟨d,rfl⟩ : ∃ d,i=p+1+d := ⟨i-(p+1),by omega⟩
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)] <;> omega
private theorem emit_run (R p dst j : ℕ) (ls : List Expr) (s : NatState)
    (dstSmall : dst<64) (base : s.mem dst=p) (big : 128 ≤ p) (space : p+j+ls.length<R)
    (valid : ∀ e∈ls, SafeRead p s.mem e ∧ e.small R s.mem) :
    ∃ t, BEval R (emitFields dst j ls) s ls.length t ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, t.mem i=extend s.mem (p+j) (ls.map (Expr.eval s.mem)) i := by
  induction ls generalizing s j with
  | nil => exact ⟨s,.skip _,rfl,rfl,fun i => by simp [extend]⟩
  | cons e es ih =>
    let u := s.put (p+j) (e.eval s.mem)
    have preserve (i : ℕ) (h : i<p) : u.mem i=s.mem i := by
      simp [u,NatState.put,Function.update_of_ne (by omega : i≠p+j)]
    have get (a : Expr) (ha : a∈es) := transferRead (R:=R) preserve a
      (valid a (by simp [ha])).1 (valid a (by simp [ha])).2
    have b : u.mem dst=p := (preserve _ (by omega)).trans base
    have len : p+(j+1)+es.length < R := by simpa [Nat.add_assoc,Nat.add_comm 1] using space
    obtain ⟨v,tr,vin,vout,vm⟩ := ih (j+1) u b len (fun a ha => (get a ha).2)
    have ptr : (pointer dst j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,base]
    have store : BEval R (.store (pointer dst j) e) s 1 u := by
      dsimp [u];rw [←ptr];apply Executes.store
      · exact ⟨⟨Or.inl dstSmall,by omega⟩,by change j<R;omega⟩
      · exact Or.inr (by rw [ptr];omega)
      · exact (valid _ (by simp)).2
    have run : BEval R (emitFields dst j (e::es)) s (1+es.length) v := .seq store tr
    refine ⟨v,by simpa [Nat.add_comm] using run,vin,vout,?_⟩
    intro i
    have ms : es.map (Expr.eval u.mem) = es.map (Expr.eval s.mem) :=
      List.map_congr_left (fun a ha => (get a ha).1)
    rw [vm,ms,show p+(j+1)=p+j+1 by omega]
    exact fresh_cons _ _ _ _ _
private theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
private theorem nodes_fit {B R top m p} (t : Bin) (h : placed B R top m p t) : below B t.raw.last := by
  induction t generalizing p with
  | tip k n => exact h.2.2.2.1
  | fork d a b ia ib => exact ib h.2.2.2.2
private theorem cached {B R top m p} (t : Bin) (h : placed B R top m p t) :
    m (p+8)=(parts t.raw.last).1 ∧ m (p+9)=(parts t.raw.last).2.1 ∧
    m (p+10)=(parts t.raw.last).2.2 ∧ m (p+11)=t.height ∧ m (p+12)=t.raw.entries.length := by
  cases t <;> exact ⟨h.2.2.1 8,h.2.2.1 9,h.2.2.1 10,h.2.2.1 11,h.2.2.1 12⟩
private theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
private theorem usable {B R top m p} (t : Bin) (h : placed B R top m p t) (fit : top≤R) :
    stored B R m p t.raw := by
  induction t generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,fitK,val⟩ := h
    exact ⟨lo,by omega,row 0,row 1,val,row 2,row 3,row 4,fitK⟩
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := h
    exact ⟨lo,by omega,row 0,row 1,row 2,row 3,row 4,nodes_fit a ha,ia ha,ib hb⟩
private theorem parent_run (R B top l r ar : ℕ) (a b : Bin) (s : NatState)
    (Bfit : B<R) (dfit : ar<R) (space : top+13<R)
    (lfit : a.height<R) (counts : a.raw.entries.length+b.raw.entries.length<R)
    (la : placed B R top s.mem l a) (rb : placed B R top s.mem r b)
    (dst : s.mem 6=top) (left : s.mem 7=l) (right : s.mem 8=r) (degree : s.mem 9=ar) :
    ∃ t, BEval R parentCmd s 13 t ∧ t.input=s.input ∧ t.output=s.output ∧
        placed B R (top+13) t.mem top (.fork ar a b) ∧
        (∀ i, i<top ∨ top+13≤ i → t.mem i=s.mem i) := by
  have ⟨lbase,lhi⟩ := before a la
  have ⟨rbase,rhi⟩ := before b rb
  have ⟨atg,al,ay,ah,ac⟩ := cached a la
  have ⟨btg,bl,byy,bh,bc⟩ := cached b rb
  have ⟨af,ag,ai⟩ := nodes_fit a la
  have ⟨bf,bg,bi⟩ := nodes_fit b rb
  have regOK (i : ℕ) (lo : i<64) (bound : s.mem i<R) : SafeRead top s.mem (reg i) ∧ (reg i).small R s.mem :=
    ⟨by change i<top;omega,Or.inl lo,bound⟩
  have cellOK (i j p : ℕ) (lo : i<64) (base : s.mem i=p) (big : 128 ≤ p)
      (limit : p+13≤top) (off : j<13) (value : s.mem (p+j)<R) :
      SafeRead top s.mem (cell i j) ∧ (cell i j).small R s.mem := by
    simp [cell,pointer,SafeRead,Expr.small,Expr.eval,Op.nat,Outside,base,lo]
    omega
  have lsafe (i : ℕ) (off : i<13) (val : s.mem (l+i)<R) := cellOK 7 i l (by decide) left lbase lhi off val
  have rsafe (i : ℕ) (off : i<13) (val : s.mem (r+i)<R) := cellOK 8 i r (by decide) right rbase rhi off val
  have L8 := lsafe 8 (by decide) (by omega)
  have L9 := lsafe 9 (by decide) (by omega)
  have L10 := lsafe 10 (by decide) (by omega)
  have L11 := lsafe 11 (by decide) (by omega)
  have L12 := lsafe 12 (by decide) (by omega)
  have R8 := rsafe 8 (by decide) (by omega)
  have R9 := rsafe 9 (by decide) (by omega)
  have R10 := rsafe 10 (by decide) (by omega)
  have R12 := rsafe 12 (by decide) (by omega)
  have one : SafeRead top s.mem 1 ∧ Expr.small R s.mem 1 := ⟨trivial,by change 1<R;omega⟩
  have add {x y : Expr} (ox : SafeRead top s.mem x ∧ x.small R s.mem) (oy : SafeRead top s.mem y ∧ y.small R s.mem) :
      SafeRead top s.mem (x+y) ∧ (x+y).small R s.mem := ⟨⟨ox.1,oy.1⟩,ox.2,oy.2⟩
  have valid : ∀ e∈parentFields,SafeRead top s.mem e ∧ e.small R s.mem := by
    intro e h
    simp only [parentFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z <;> subst e
    all_goals first | assumption | exact add L11 one | exact add L12 R12 | apply regOK _ (by decide) (by omega)
  obtain ⟨t,run,hin,hout,write⟩ := emit_run R top 6 0 parentFields s (by decide) dst (by omega) space valid
  have values : parentFields.map (Expr.eval s.mem)=(Bin.fork ar a b).fields l r := by
    simp [parentFields,Bin.fields,Bin.raw,Bin.height,Shape.last,Shape.entries,cell,pointer,Expr.eval,Op.nat,left,right,degree,atg,al,ay,ah,ac,btg,bl,byy,bc]
  simp only [Nat.add_zero,values] at write
  have len : ((Bin.fork ar a b).fields l r).length=13 := by rfl
  have outside (i : ℕ) (hi : i<top ∨ top+13≤ i) : t.mem i=s.mem i := by
    rw [write]
    rcases hi with lo|hi
    · simp [extend,show ¬(top≤ i) by omega]
    · simp [extend,show top≤ i by omega,List.getElem?_eq_none (by omega : ((Bin.fork ar a b).fields l r).length ≤ i-top)]
  have row (i : Fin 13) : t.mem (top+i)=((Bin.fork ar a b).fields l r)[i.val]! := by
    have lim : i.val < ((Bin.fork ar a b).fields l r).length := by simpa [len] using i.isLt
    simp [write,extend,List.getElem?_eq_getElem lim,lim]
  have tl : t.mem (top+5)=l := row 5
  have tr : t.mem (top+6)=r := row 6
  refine ⟨t,run,hin,hout,⟨by omega,by omega,?_,?_,?_⟩,outside⟩
  · rw [tl,tr];exact row
  · rw [tl];exact monotonePlaced a la (by omega) (fun i _ hi => outside i (Or.inl hi))
  · rw [tr];exact monotonePlaced b rb (by omega) (fun i _ hi => outside i (Or.inl hi))
private theorem leaf_run (R B top n : ℕ) (k : Key) (s : NatState) (big : 128 ≤ top)
    (space : top+13<R) (nf : n+1<R) (bf : B<R) (kb : below B k)
    (dst : s.mem 6=top) (tag : s.mem 7=(parts k).1) (arg : s.mem 8=(parts k).2.1)
    (arg2 : s.mem 9=(parts k).2.2) (name : s.mem 10=n) : Built B R top leafCmd s (.tip k n) := by
  obtain ⟨ft,fa,fb⟩ := kb
  have regOK (i : ℕ) (lo : i<64) (bound : s.mem i<R) : SafeRead top s.mem (reg i) ∧ (reg i).small R s.mem :=
    ⟨by change i<top;omega,Or.inl lo,bound⟩
  have valid : ∀ e∈leafFields,SafeRead top s.mem e ∧ e.small R s.mem := by
    intro e h
    simp only [leafFields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with z|z|z|z|z|z|z|z|z|z|z|z|z <;> subst e
    all_goals first | apply regOK _ (by decide) (by omega) | exact ⟨trivial,by change 0<R;omega⟩ | exact ⟨trivial,by change 1<R;omega⟩
  obtain ⟨t,run,hin,hout,write⟩ := emit_run R top 6 0 leafFields s (by decide) dst big space valid
  have values : leafFields.map (Expr.eval s.mem)=(Bin.tip k n).fields 0 0 := by
    simp [leafFields,Bin.fields,Bin.raw,Bin.height,Shape.last,Shape.entries,Expr.eval,tag,arg,arg2,name]
  simp only [Nat.add_zero,values] at write
  have len : ((Bin.tip k n).fields 0 0).length=13 := by rfl
  have row (i : Fin 13) : t.mem (top+i)=((Bin.tip k n).fields 0 0)[i.val]! := by
    have lim : i.val < ((Bin.tip k n).fields 0 0).length := by simpa [len] using i.isLt
    simp [write,extend,lim]
  have tl : t.mem (top+5)=0 := row 5
  have tr : t.mem (top+6)=0 := row 6
  refine ⟨t,run,hin,hout,⟨big,by omega,?_,⟨ft,fa,fb⟩,nf⟩,?_⟩
  · rw [tl,tr];exact row
  · intro i hi;rw [write];rcases hi with lo|hi
    · simp [extend,show ¬(top≤ i) by omega]
    · simp [extend,show top≤ i by omega,List.getElem?_eq_none (by omega : ((Bin.tip k n).fields 0 0).length ≤ i-top)]
theorem solution (R B top : ℕ) (s : NatState) :
    (∀ (k : Key) (n : ℕ), 128 ≤ top → top+13<R → n+1<R → B<R → below B k →
      s.mem 6=top → s.mem 7=(parts k).1 → s.mem 8=(parts k).2.1 → s.mem 9=(parts k).2.2 → s.mem 10=n →
      Built B R top leafCmd s (.tip k n)) ∧
    (∀ (a b : Bin) (l r ar : ℕ), B<R → ar<R → top+13<R → a.height<R → a.raw.entries.length+b.raw.entries.length<R →
      placed B R top s.mem l a → placed B R top s.mem r b →
      s.mem 6=top → s.mem 7=l → s.mem 8=r → s.mem 9=ar → Built B R top parentCmd s (.fork ar a b)) ∧
    (∀ (p : ℕ) (a : Bin), placed B R top s.mem p a → top≤R → stored B R s.mem p a.raw) ∧
    ∀ (σ w : ℕ) (cmd : Cmd) (a : Bin), R=cap σ → (cmd=leafCmd ∨ cmd=parentCmd) →
      Built B R top cmd s a → (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w), c.pc=pc → At P pc (cmd.emit.code pc) → Matches s (view c) →
        ∃ steps, steps ≤ (cmd.emit.size+2)*13 ∧
          let out := run P ω c steps
          out.pc=pc+cmd.emit.size ∧ placed B R (top+13) (fun i => (out.mem i).toNat) top a ∧
          out.input=c.input ∧ out.output=c.output ∧
          (∀ i, Outside 64 i → (i<top ∨ top+13 ≤ i) → out.mem i=c.mem i) ∧
          (∀ i, i<steps → ¬ IsCompleted P (run P ω c i)) ∧
          ∀ i ≤ steps, (run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i)≤usedCells c+i := by
  refine ⟨fun k n => leaf_run R B top n k s,fun a b l r ar => parent_run R B top l r ar a b s,fun p a => usable a,?_⟩
  intro σ w cmd a eq choice block wide P ω pc c entry code start
  subst R
  have room : cmd.room := by
    rcases choice with rfl|rfl
    · unfold leafCmd leafFields;dsimp [emitFields,pointer,Cmd.room,Expr.need];decide
    · unfold parentCmd parentFields;dsimp [emitFields,cell,pointer,Cmd.room,Expr.need];decide
  obtain ⟨t,tr,hin,hout,layout,frame⟩ := block
  obtain ⟨n,time,exit,aligned,internal,coins⟩ := native_command_link cmd room σ w wide s t 13 tr P ω pc c entry code start
  refine ⟨n,time,exit,?_,aligned.input.trans (hin.trans start.input.symm),aligned.output.trans (hout.trans start.output.symm),?_,fun i h => (internal i h).2.2,coins⟩
  · exact monotonePlaced a layout le_rfl (fun i lo _ => aligned.mem i (Or.inr lo))
  · intro i ext hi;apply BitVec.eq_of_toNat_eq
    exact (aligned.mem i ext).trans ((frame i hi).trans (start.mem i ext).symm)
