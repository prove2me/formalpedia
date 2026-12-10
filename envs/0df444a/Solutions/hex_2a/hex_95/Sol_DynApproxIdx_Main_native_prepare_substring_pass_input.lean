-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_substring_pass_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:29:15.377666+00:00
-- url     : https://prove2.me/submissions/488158a7-7c6e-49be-8ddb-2dfca8752e96

import Definitions.hex_a8.hex_6f.Def_DynApproxIdx_Main_NativeSubstringPassInput

open DynApproxIdx.Main NumericParsePass NativeNumericFormation RangeTree.RAM SignatureArena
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
  simp [extend,show p+1+d-p= d+1 by omega,Function.update_of_ne (by omega : p+1+d≠p)];omega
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

open NativeSubstringPassInput NativeNumericBatch
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)

private theorem arrCat {m : ℕ → ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hl : i<(a++b).length := by simp;omega
      rw [h i hl,getElem!_pos (a++b) i hl,getElem!_pos a i hi,List.getElem_append_left hi]
    · intro i hi
      have hl : a.length+i<(a++b).length := by simp;omega
      rw [Nat.add_assoc,h (a.length+i) hl,getElem!_pos (a++b) (a.length+i) hl,getElem!_pos b i hi,List.getElem_append_right (by omega : a.length≤a.length+i)]
      simp
  · rintro ⟨hl,hr⟩ i hi
    rw [List.length_append] at hi
    by_cases small : i<a.length
    · rw [hl _ small,getElem!_pos a i small,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_left small]
    · have good : i-a.length<b.length := by omega
      rw [show p+i=p+a.length+(i-a.length) by omega,hr _ good,getElem!_pos b (i-a.length) good,getElem!_pos (a++b) i (by simp;omega),List.getElem_append_right (by omega)]

private theorem recLen (width : ℕ → ℕ) (x : Item) : (descriptor width x).length=6 := by
  cases x with | keep => rfl | make k => cases k <;> rfl
private theorem recordLen (width : ℕ → ℕ) (xs : List Item) : (records width xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change (descriptor width x++records width xs).length=6*(xs.length+1);rw [List.length_append,recLen,ih];omega
private theorem dataLen (mode : Pass) (w side) (bs : List Packet) : (data mode w side bs).length=3*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (payload mode w side b++data mode w side bs).length=3*(bs.length+1)
    rw [List.length_append,ih];change 3+_= _;omega

private def Stage (regSet : Finset ℕ) (s d : NatState) (p : ℕ) (out : List ℕ) :=
  d.mem 35=p+out.length ∧ wordsAt d.mem p out ∧ d.input=s.input ∧ d.output=s.output ∧
  ∀j,j∉regSet → (j<p ∨ p+out.length≤j) → d.mem j=s.mem j
private theorem idleStage (rs : Finset ℕ) (s : NatState) {p : ℕ} (ptr : s.mem 35=p) : Stage rs s s p [] := by
  refine ⟨by simpa using ptr,?_,rfl,rfl,fun _ _ _=>rfl⟩
  intro i hi;exact False.elim (Nat.not_lt_zero i hi)
private theorem stageWeaken {rs ss s d p xs} (h : Stage rs s d p xs) (le : rs⊆ss) : Stage ss s d p xs :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun j nr => h.2.2.2.2 j (fun z=>nr (le z))⟩
private theorem joinStage {rs s u d p xs ys} (a : Stage rs s u p xs) (b : Stage rs u d (p+xs.length) ys)
    (low : ∀j∈rs,j<p) : Stage rs s d p (xs++ys) := by
  refine ⟨by simpa only [List.length_append,Nat.add_assoc] using b.1,arrCat.mpr ⟨arrChange a.2.1 ?_,b.2.1⟩,b.2.2.1.trans a.2.2.1,b.2.2.2.1.trans a.2.2.2.1,?_⟩
  · intro j lo hi;exact b.2.2.2.2 j (fun h=>by have := low _ h;omega) (.inl hi)
  · intro j nr range;rw [List.length_append] at range
    exact (b.2.2.2.2 j nr (by omega)).trans (a.2.2.2.2 j nr (by omega))

private def V (R p : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.eval s.mem=x ∧ SafeRead p s.mem e ∧ e.small R s.mem
private theorem regV {R p r x : ℕ} {s : NatState} (tiny : r<64) (base : 128 ≤ p) (val : s.mem r=x) (small : x<R) : V R p s (reg r) x :=
  ⟨val,by change r<p;omega,Or.inl tiny,val.trans_lt small⟩
private theorem litV {R p x : ℕ} {s : NatState} (bound:x<R) : V R p s (.lit x) x := ⟨rfl,trivial,bound⟩
private theorem slotV {R p r a x v : ℕ} {s : NatState} {e : Expr} (tiny : r<64) (base : 128 ≤ a) (low : a+x<p) (cap : p<R)
    (addr : s.mem r=a) (id : V R p s e x) (eq : s.mem (a+x)=v) (small : v<R) : V R p s (slot r e) v := by
  have add : (reg r+e).eval s.mem=a+x := by change s.mem r+e.eval s.mem=_;rw [addr,id.1]
  have rv := regV (s:=s) (p:=p) tiny (by omega) addr (by omega : a<R)
  refine ⟨by change s.mem ((reg r+e).eval s.mem)=v;rwa [add],⟨⟨rv.2.1,id.2.1⟩,by rwa [add]⟩,⟨rv.2.2,id.2.2⟩,Or.inr (by rw [add];omega),?_⟩
  change s.mem ((reg r+e).eval s.mem)<R;rwa [add,eq]

private theorem emitRun (mode : Pass) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) (id n : Expr) {x m R p wb sb}
    (big : 128 ≤ p) (cap : p+3<R) (ptr : s.mem 35=p) (width : s.mem 47=wb) (bits : s.mem 46=sb)
    (wl : 128 ≤ wb) (sl : 128 ≤ sb) (wa : wb+x<p) (sa : sb+x<p)
    (wc : s.mem (wb+x)=w x) (bc : s.mem (sb+x)=flag side x) (wf : w x<R)
    (iv : V R p s id x) (nv : V R p s n m) : ∃ d : NatState, BEval R (emitOne mode id n) s 4 d ∧ Stage {35} s d p (payload mode w side (x,m)) := by
  let tag := match mode with | .runs => n | .pairs => slot 46 id
  let es := [id,slot 47 id,tag]
  have ww:=slotV (r:=47) (by decide) wl wa (by omega) width iv wc wf
  have bw : flag side x<R := by unfold flag;split <;> omega
  have bb:=slotV (r:=46) (by decide) sl sa (by omega) bits iv bc bw
  have fv : V R p s tag (match mode with | .runs=>m | .pairs=>flag side x) := by cases mode <;> first | exact nv | exact bb
  have safe : ∀e∈es,SafeRead p s.mem e ∧ e.small R s.mem := by
    intro e h;rcases (show e=id ∨ e=slot 47 id ∨ e=tag by simpa [es] using h) with rfl|rfl|rfl
    exacts [iv.2,ww.2,fv.2]
  have vals : es.map (Expr.eval s.mem)=payload mode w side (x,m) := by cases mode <;> simp only [es,payload,List.map_cons,List.map_nil,iv.1,ww.1,fv.1]
  obtain ⟨u,act,ui,uo,uf⟩:=emit_run R p 35 0 es s (by decide) ptr big cap safe
  have low {j : ℕ} (hj : j<p) : u.mem j=s.mem j := by rw [uf];simp [extend,show ¬ p≤j by omega]
  have u35 := (low (by omega : 35<p)).trans ptr
  let d:=u.put 35 (p+3)
  have last : BEval R (.set 35 (reg 35+3)) u 1 d := by
    change BEval _ _ _ _ (u.put 35 (p+3))
    rw [←u35];exact .set ⟨⟨Or.inl (by decide),by omega⟩,by change 3<R;omega⟩
  refine ⟨d,.seq act last,by simp [d,NatState.put,payload],?_,ui,uo,?_⟩
  · intro i hi
    have ne : p+i≠35 := by omega
    change (Function.update u.mem 35 (p+3)) (p+i)=_
    rw [Function.update_of_ne ne,uf,Nat.add_zero,vals,extend,if_pos (by omega),show p+i-p=i by omega,List.getElem?_eq_getElem hi,getElem!_pos (payload mode w side (x,m)) i hi]
    rfl
  · intro j nr rg
    have ne : j≠35 := by simpa using nr
    change (Function.update u.mem 35 (p+3)) j=_
    rw [Function.update_of_ne ne,uf,Nat.add_zero]
    rcases rg with low|high
    · simp [extend,show ¬p≤j by omega]
    · change p+3≤j at high
      simp [extend,show p≤j by omega,List.getElem?_eq_none (by change 3≤j-p;omega : (es.map (Expr.eval s.mem)).length≤j-p)]
private def Tables (g : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) :=
  s.mem 47=g.widthBase ∧ s.mem 46=g.sideBase ∧ ∀b∈g.items,s.mem (g.widthBase+b.1)=w b.1 ∧ s.mem (g.sideBase+b.1)=flag side b.1
private theorem tableMove {g : Plan} {R w side s d} (good : g.good R w) (t : Tables g w side s)
    (keep : ∀j, j<g.dst → (j=47 ∨ j=46 ∨ 128≤j) → d.mem j=s.mem j) : Tables g w side d := by
  obtain ⟨wl,wh,sl,sh,_,_,_,_,_,mem⟩:=good
  refine ⟨(keep 47 (by omega) (by simp)).trans t.1,(keep 46 (by omega) (by simp)).trans t.2.1,?_⟩
  intro b hb
  have bi := (mem b hb).1
  have h:=t.2.2 b hb
  exact ⟨(keep _ (by omega) (by omega)).trans h.1,(keep _ (by omega) (by omega)).trans h.2⟩

private theorem handlesMove (xs : List ℕ) {s d : NatState} {p} (old : Handles s.mem p xs)
    (eq : ∀j,p≤j → j<p+6*xs.length → d.mem j=s.mem j) : Handles d.mem p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.length_cons] at eq
    exact ⟨(eq _ (by omega) (by omega)).trans old.1,ih old.2 (fun j hj lt=>eq j (by omega) (by omega))⟩

private theorem emitFrom (mode : Pass) (g : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) {R dst x m}
    (good : g.good R w) (table : Tables g w side s) (member : (x,m)∈g.items) (above : g.dst≤dst)
    (cap : dst+3<R) (ptr : s.mem 35=dst) (id n : Expr) (iv : V R dst s id x) (nv : V R dst s n m) :
    ∃ d : NatState,BEval R (emitOne mode id n) s 4 d ∧ Stage {35} s d dst (payload mode w side (x,m)) := by
  obtain ⟨wl,wh,sl,sh,_,_,_,_,_,valid⟩:=good
  have ⟨bx,bw,_⟩:=valid (x,m) member
  change x<g.radix at bx
  have ⟨wc,bc⟩:=table.2.2 (x,m) member
  exact emitRun mode w side s id n (by omega) cap ptr table.1 table.2.1 wl sl (by omega) (by omega) wc bc bw iv nv

private theorem scanPart (mode : Pass) (g : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) {R r e}
    (good : g.good R w) (rChoice : r=30 ∨ r=33) (eChoice : e=29 ∨ e=32)
    (xs : List ℕ) (s : NatState) (p dst : ℕ) (low : 128 ≤ p) (sep : p+6*xs.length≤g.dst)
    (above : g.dst≤dst) (cap : dst+3*xs.length<R) (rd : s.mem r=p) (end' : s.mem e=p+6*xs.length)
    (ptr : s.mem 35=dst) (input : Handles s.mem p xs) (table : Tables g w side s) (mem : ∀x∈xs,(x,1)∈g.items) :
    ∃ d, BEval R (copyPart mode r e) s (6*xs.length+1) d ∧ Stage {r,35} s d dst (data mode w side (units xs)) := by
  induction xs generalizing s p dst with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at *
    refine ⟨s,Executes.stop (a:=reg r) (b:=reg e) ⟨(regV (p:=dst) (by omega) (by omega) rd (by omega)).2.2,(regV (p:=dst) (by omega) (by omega) end' (by omega)).2.2⟩ ?_,idleStage _ _ ptr⟩
    change s.mem e ≤ s.mem r;omega
  | cons x xs ih =>
    simp only [List.length_cons] at sep end' cap ⊢
    have ns : r≠35 := by omega
    have xe := mem x (by simp)
    have bx := (good.2.2.2.2.2.2.2.2.2 (x,1) xe).1
    change x<g.radix at bx
    have wh:=good.2.1
    have rv:=regV (p:=dst) (by omega) (by omega) rd (by omega : p<R)
    have ev:=regV (R:=R) (p:=dst) (by omega) (by omega) end' (by omega)
    have iv : V R dst s (cell r 5) x := slotV (e:=(5 : Expr)) (x:=5) (p:=dst) (by omega) low (by omega) (by omega) rd (litV (by change 5<R;omega)) input.1 (by omega)
    obtain ⟨u,put,fu⟩:=emitFrom mode g w side s good table xe above (by omega) ptr _ _ iv (litV (by change 1<R;omega))
    have ur := (fu.2.2.2.2 r (by simpa using ns) (.inl (by omega))).trans rd
    let v:=u.put r (p+6)
    have vreg : v.mem r=p+6 := by simp [v,NatState.put]
    have vf {j} (ne : j≠r) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne ne]
    have bump : BEval R (.set r (reg r+6)) u 1 v := by
      change BEval _ _ _ _ (u.put r (p+6));rw [←ur]
      exact .set ⟨⟨Or.inl (by omega),by omega⟩,by change 6<R;omega⟩
    have first : Stage {r,35} s v dst (payload mode w side (x,1)) := by
      refine ⟨(vf (by omega)).trans fu.1,arrChange fu.2.1 (fun j lo _ => vf (by omega)),fu.2.2.1,fu.2.2.2.1,?_⟩
      intro j nr rg
      have ⟨n1,n2⟩ : j≠r ∧ j≠35 := by simpa using nr
      exact (vf n1).trans (fu.2.2.2.2 j (by simpa using n2) rg)
    have transport (j : ℕ) (bound : j<g.dst) (ne : j≠r ∧ j≠35) := first.2.2.2.2 j (by simpa using ne) (Or.inl (by omega))
    have vin:=handlesMove xs input.2 (d:=v) (fun j hj lt => transport j (by omega) (by omega))
    have vt:=tableMove good table (d:=v) (fun j h disj => transport j h (by omega))
    have vEnd : v.mem e=p+6+6*xs.length := by rw [transport e (by omega) (by omega),end'];omega
    obtain ⟨d,tail_,fd⟩:=ih v (p+6) (dst+3) (by omega) (by omega) (by omega) (by omega) vreg vEnd first.1 vin vt
      (fun z hz=>mem z (List.mem_cons_of_mem _ hz))
    have action : BEval R (copyPart mode r e) s (1+(4+1)+(6*xs.length+1)) d := Executes.more (s:=s) (a:=reg r) (b:=reg e) ⟨rv.2.2,ev.2.2⟩ (by change s.mem r < s.mem e;omega) (.seq put bump) tail_
    exact ⟨d,by rwa [show 6*(xs.length+1)+1=1+(4+1)+(6*xs.length+1) by omega],joinStage first fd (fun j hj=>by simp at hj;omega)⟩
private theorem copyEndpoint (mode : Pass) (g : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) {R ri rn}
    (good : g.good R w) (iSmall : ri<64) (nSmall : rn<64) (z : EndRow) (s : NatState) (dst : ℕ)
    (above : g.dst≤dst) (cap : dst+3*z.toList.length<R) (ptr : s.mem 35=dst) (info : EndRegs s ri rn z)
    (table : Tables g w side s) (mem : ∀b∈z.toList,b∈g.items) :
    ∃ (cost : ℕ) (d : NatState),cost≤6*z.toList.length+1 ∧ BEval R (copyEnd mode ri rn) s cost d ∧ Stage {35} s d dst (data mode w side z.toList) := by
  have wl:=good.1
  have wh:=good.2.1
  cases z with
  | none =>
    change s.mem rn=0 at info
    change dst+3*0<R at cap
    have test:=regV (R:=R) (p:=dst) nSmall (by omega) info (by omega)
    exact ⟨_,s,by decide,Executes.no (a:=(0:Expr)) (b:=reg rn) ⟨(litV (p:=dst) (s:=s) (by omega : 0<R)).2.2,test.2.2⟩ (by rw [test.1];rfl) (.skip _),idleStage _ _ ptr⟩
  | some b =>
    obtain ⟨x,m⟩:=b
    have ⟨iv,mv,pos⟩:=info
    have member:=mem (x,m) (by simp)
    have ⟨bx,_,bm⟩:=good.2.2.2.2.2.2.2.2.2 _ member
    change x<g.radix at bx
    change dst+3*1<R at cap
    have rv:=regV (R:=R) (p:=dst) iSmall (by omega) iv (by omega)
    have h : V R dst s (reg ri-1) x :=
      ⟨by change s.mem ri-1=x;rw [iv];omega,⟨rv.2.1,trivial⟩,rv.2.2,(litV (p:=dst) (s:=s) (by omega : 1<R)).2.2⟩
    have n:=regV (R:=R) (p:=dst) nSmall (by omega) mv bm
    obtain ⟨d,act,out⟩:=emitFrom mode g w side s good table member above (by omega) ptr _ _ h n
    exact ⟨_,d,by change 5≤7;decide,Executes.yes (a:=(0:Expr)) (b:=reg rn) ⟨(litV (p:=dst) (s:=s) (by omega : 0<R)).2.2,n.2.2⟩ (by change 0<s.mem rn;omega) act,by simpa [data] using out⟩

private def allRegs : Finset ℕ := {30,33,35}
private theorem dataJoin (mode : Pass) (w side) (a b : List Packet) :
    data mode w side (a++b)=data mode w side a++data mode w side b := by simp [data,List.flatMap_append]
private theorem appendOut (mode : Pass) (w side) (s u d : NatState) (dst : ℕ) (a b : List Packet)
    (big : 128 ≤ dst) (left : Stage allRegs s u dst (data mode w side a))
    (right : Stage allRegs u d (dst+3*a.length) (data mode w side b)) : Stage allRegs s d dst (data mode w side (a++b)) := by
  rw [dataJoin]
  apply joinStage left
  · simpa only [dataLen] using right
  · intro j hj;simp [allRegs] at hj;omega

private theorem runAll (mode : Pass) (R : ℕ) (g : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) (good : g.good R w)
    (ready : g.ready w side s) : Result mode R g w side s := by
  obtain ⟨width,bits,r30,r29,r33,r32,r35,li,ri,le',re',plane⟩:=ready
  have tb : Tables g w side s := ⟨width,bits,plane⟩
  obtain ⟨wl,wh,sl,sh,lb,le,rb,re,cap,vals⟩:=good
  let L:=units g.leftIds
  let A:=g.leftEnd.toList
  let B:=g.rightEnd.toList
  let T:=units g.rightIds
  have len : g.items.length=g.leftIds.length+A.length+B.length+g.rightIds.length := by simp [Plan.items,blocks,units,A,B,Nat.add_assoc]
  have la : L.length=g.leftIds.length := by simp [L,units]
  have ta : T.length=g.rightIds.length := by simp [T,units]
  have lmem (x : ℕ) (hx : x∈g.leftIds) : (x,1)∈g.items := by simp [Plan.items,blocks,units,hx]
  have amem (z : Packet) (hz : z∈A) : z∈g.items := by simp [Plan.items,blocks,show z∈g.leftEnd.toList from hz]
  have bmem (z : Packet) (hz : z∈B) : z∈g.items := by simp [Plan.items,blocks,show z∈g.rightEnd.toList from hz]
  have rmem (x : ℕ) (hx : x∈g.rightIds) : (x,1)∈g.items := by simp [Plan.items,blocks,units,hx]
  have good' : g.good R w := ⟨wl,wh,sl,sh,lb,le,rb,re,cap,vals⟩
  obtain ⟨u,first,fu⟩:=scanPart mode g w side good' (.inl rfl) (.inl rfl) g.leftIds s g.leftBase g.dst lb le le_rfl (by omega) r30 r29 r35 li tb lmem
  let p:=g.dst+3*L.length
  have u35 : u.mem 35=p := by simpa [p,L,dataLen] using fu.1
  have ku (j : ℕ) (lo : j<g.dst) (ne : j≠30 ∧ j≠35) := fu.2.2.2.2 j (by simpa using ne) (Or.inl lo)
  have ut:=tableMove good' tb (d:=u) (fun j lo h=>ku _ lo (by omega))
  have lr : EndRegs u 52 51 g.leftEnd := by
    cases z : g.leftEnd with
    | none => rw [z] at le';exact (ku 51 (by omega) (by decide)).trans le'
    | some row => obtain ⟨x,m⟩:=row;rw [z] at le';exact ⟨(ku 52 (by omega) (by decide)).trans le'.1,(ku 51 (by omega) (by decide)).trans le'.2.1,le'.2.2⟩
  obtain ⟨ka,v,abound,enda,fv⟩:=copyEndpoint mode g w side good' (by decide : 52<64) (by decide : 51<64) g.leftEnd u p
    (by dsimp [p];omega) (by change p+3*A.length<R;dsimp [p];omega) u35 lr ut amem
  let q:=p+3*A.length
  have v35 : v.mem 35=q := by simpa [q,A,dataLen] using fv.1
  have kv (j : ℕ) (lo : j<g.dst) (ne : j≠35) := fv.2.2.2.2 j (by simpa using ne) (Or.inl (by dsimp [p];omega))
  have vt:=tableMove good' ut (d:=v) (fun j lo h=>kv _ lo (by omega))
  have backV (j : ℕ) (lo : j<g.dst) (ne : j≠30 ∧ j≠35) := (kv j lo ne.2).trans (ku j lo ne)
  have rr : EndRegs v 56 55 g.rightEnd := by
    cases z : g.rightEnd with
    | none => rw [z] at re';exact (backV 55 (by omega) (by decide)).trans re'
    | some row => obtain ⟨x,m⟩:=row;rw [z] at re';exact ⟨(backV 56 (by omega) (by decide)).trans re'.1,(backV 55 (by omega) (by decide)).trans re'.2.1,re'.2.2⟩
  obtain ⟨kb,z,bbound,endb,fz⟩:=copyEndpoint mode g w side good' (by decide : 56<64) (by decide : 55<64) g.rightEnd v q
    (by dsimp [q,p];omega) (by change q+3*B.length<R;dsimp [q,p];omega) v35 rr vt bmem
  let h:=q+3*B.length
  have z35 : z.mem 35=h := by simpa [h,B,dataLen] using fz.1
  have kz (j : ℕ) (lo : j<g.dst) (ne : j≠35) := fz.2.2.2.2 j (by simpa using ne) (Or.inl (by dsimp [q,p];omega))
  have zt:=tableMove good' vt (d:=z) (fun j lo disj=>kz _ lo (by omega))
  have backZ (j : ℕ) (lo : j<g.dst) (ne : j≠30 ∧ j≠35) := (kz j lo ne.2).trans (backV j lo ne)
  have zr:=handlesMove g.rightIds ri (d:=z) (fun j lo hi=>backZ _ (by omega) (by omega))
  obtain ⟨d,last,fd⟩:=scanPart mode g w side good' (.inr rfl) (.inr rfl) g.rightIds z g.rightBase h rb re
    (by dsimp [h,q,p];omega) (by dsimp [h,q,p];omega) ((backZ 33 (by omega) (by decide)).trans r33) ((backZ 32 (by omega) (by decide)).trans r32) z35 zr zt rmem
  have small : 128≤g.dst := by omega
  have f1:=appendOut mode w side s u v g.dst L A small (stageWeaken fu (by decide)) (stageWeaken fv (by decide))
  have qeq : g.dst+3*(L++A).length=q := by simp [q,p];omega
  have heq : g.dst+3*(L++A++B).length=h := by simp [h,q,p];omega
  have f2:=appendOut mode w side s v z g.dst (L++A) B small f1 (by rw [qeq];exact stageWeaken fz (by decide))
  have f3:=appendOut mode w side s z d g.dst (L++A++B) T small f2 (by rw [heq];exact stageWeaken fd (by decide))
  change Stage allRegs s d g.dst (data mode w side g.items) at f3
  have lenA : g.leftEnd.toList.length=A.length:=rfl
  have lenB : g.rightEnd.toList.length=B.length:=rfl
  refine ⟨_,d,?_,.seq first (.seq enda (.seq endb last)),by simpa only [dataLen] using f3.1,f3.2.1,f3.2.2.1,f3.2.2.2.1,?_⟩
  · omega
  · simpa only [dataLen,allRegs] using f3.2.2.2.2
private theorem handlesOfNamed (w : ℕ→ℕ) (t : OrderedNameTable.Table) (rs : List Item) (mem : ℕ→ℕ) (pos : ℕ)
    (input : wordsAt mem pos (named w t rs)) : Handles mem pos (pack t rs).1 := by
  induction rs generalizing t pos with
  | nil => trivial
  | cons r rs ih =>
    let a:=NumericParsePass.put t r
    have length : (filled w r a.1).length=6 := by simp [filled,recLen]
    have ⟨head,tail⟩:=arrCat.mp (show wordsAt mem pos (filled w r a.1++named w a.2 rs) from input)
    rw [length] at tail
    refine ⟨(head 5 (by omega)).trans ?_,ih a.2 (pos+6) tail⟩
    cases r with
    | keep i => rfl
    | make k => cases k <;> rfl

theorem solution : InputSpec := by
  refine ⟨runAll,?_,?_,handlesOfNamed⟩
  · intro mode;cases mode <;> dsimp [NativeSubstringPassInput.program,copyPart,copyEnd,emitOne,emitFields,slot,cell,pointer,Cmd.room,Expr.need] <;> (repeat' apply And.intro) <;> decide
  · intro w side bs
    induction bs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs ih =>
      change payload .runs w side b++data .runs w side bs=_ ∧ payload .pairs w side b++data .pairs w side bs=_
      rw [ih.1,ih.2];exact ⟨rfl,rfl⟩
