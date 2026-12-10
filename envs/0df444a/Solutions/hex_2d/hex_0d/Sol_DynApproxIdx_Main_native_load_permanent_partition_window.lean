-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_permanent_partition_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:29:14.757365+00:00
-- url     : https://prove2.me/submissions/67ecc8b3-a0db-4f09-a6f6-62d50417a633

import Definitions.hex_36.hex_dc.Def_DynApproxIdx_Main_NativePermanentSideArguments
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad NativeAdvanceEditPatchHeader
open TemporarySideJournal NativeLazyParseSide NativeEmittedSidePackets NativeFragmentSplit NativePermanentSideArguments
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private def Frozen (s d : NatState) := ∀i,128 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,(x.1<64) ∧ ∀d:NatState,Frozen s d →
  x.2.1.small R d.mem ∧ x.2.1.eval d.mem=x.2.2
private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem evalPlan {R s} (a : Assigns) (ok : Allowed R s a) (d : NatState) (same : Frozen s d) :
    BEval R (ops a) d a.length (vals a d) := by
  induction a generalizing d with
  | nil => exact .skip _
  | cons h t ih =>
    have ⟨tiny,valid⟩:=ok h (by simp)
    have ⟨v,e⟩:=valid d same
    have put : BEval R (.set h.1 h.2.1) d 1 (d.put h.1 h.2.2) := e ▸ Executes.set v
    have tail:=ih (fun x inc=>ok x (List.mem_cons_of_mem _ inc)) (d.put h.1 h.2.2) (fun i hi=>(putEq _ _ _ _ (by omega)).trans (same i hi))
    obtain ⟨r,expr,n⟩:=h
    change BEval _ (.seq (.set r expr) (ops t)) d (t.length+1) (vals t (d.put r n))
    rw [Nat.add_comm t.length 1];exact .seq put tail
private theorem valuesKeep (a : Assigns) (s : NatState) : (vals a s).input=s.input ∧ (vals a s).output=s.output ∧
    ∀i,(∀x∈a,x.1≠i) → (vals a s).mem i=s.mem i := by
  induction a generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih =>
    have ⟨ip,ot,keep⟩:=ih (s.put h.1 h.2.2)
    exact ⟨ip,ot,fun i hi=>(keep _ (fun x hx=>hi _ (List.mem_cons_of_mem _ hx))).trans (putEq _ _ _ _ (hi _ (by simp)).symm)⟩
private theorem loaded (a : Assigns) (s : NatState) (uniq : (a.map Prod.fst).Nodup) {x} (mem : x∈a) : (vals a s).mem x.1=x.2.2 := by
  induction a generalizing s with
  | nil => cases mem
  | cons h t ih =>
    have ⟨absent,uniq'⟩:=List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with rfl|inT
    · have h:= (valuesKeep t (s.put x.1 x.2.2)).2.2 x.1 (fun z hz eq=>absent (List.mem_map.mpr ⟨z,hz,eq⟩))
      exact h.trans (by simp [NatState.put])
    · exact ih (s.put h.1 h.2.2) uniq' inT
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem atLit {R i v : ℕ} (s : NatState) (hi:128 ≤ i) (addr:i<R) (hit:s.mem i=v) (fit:v<R) : V R s (loadWord i) v :=
  ⟨⟨addr,.inr hi,hit.trans_lt fit⟩,hit⟩

theorem solution : NativePermanentSideArguments.Spec := by
  refine ⟨?_,?_⟩
  · intro R base U src n which W s h0 baseLo cap srcCap hb hu hsrc hn stored fits
    let A:Assigns:=[(40,field 0,W.emptySide),(41,field 1,W.emptyFlag),(42,field 2,W.side),(43,field 3,W.flag),
      (35,field 4,W.packets),(57,field 4,W.packets),(59,field 5,W.work),(60,field 6,W.journal),
      (30,loadWord (startField which),src),(29,loadWord (startField which)+6*loadWord (startField which+1),src+6*n)]
    let d:=vals A s
    have UFit : U<R := by unfold layoutAddress at cap;omega
    have baseFit : base<R := by unfold layoutAddress at cap;omega
    have slotLow : 151 ≤ startField which := by cases which <;> decide
    have slotHigh : startField which+1 ≤ 154 := by cases which <;> decide
    have read (u : NatState) (eq : Frozen s u) (i x : ℕ) (lo:128 ≤ i) (hi:i<R) (hit:s.mem i=x) (small:x<R) : V R u (loadWord i) x :=
      atLit u lo hi ((eq i lo).trans hit) small
    have position (u : NatState) (eq : Frozen s u) : V R u addr (layoutAddress base U) := by
      have a:=read u eq patchBase base (by decide) h0 hb baseFit
      have b:=read u eq (header+7) U (by decide) (by change 135<R;omega) hu UFit
      refine ⟨⟨a.1,by exact ⟨by change 4<R;omega,b.1⟩⟩,?_⟩
      change (loadWord patchBase).eval u.mem+4*(loadWord (header+7)).eval u.mem=_
      rw [a.2,b.2];rfl
    have slot (u : NatState) (eq : Frozen s u) (i : ℕ) (hi:i<7) : V R u (field i) W.words[i]! := by
      have pa:=position u eq
      have a : (addr+Expr.lit i).eval u.mem=layoutAddress base U+i := by change addr.eval u.mem+i=_;rw [pa.2]
      have lo : 128 ≤ layoutAddress base U+i := by unfold layoutAddress;omega
      have h : i<W.words.length := hi
      have w : W.words[i]!<R := fits _ (by rw [getElem!_pos W.words i h];exact List.getElem_mem h)
      have atV : (field i).eval u.mem=W.words[i]! := by change u.mem ((addr+Expr.lit i).eval u.mem)=_;rw [a,eq _ lo,stored i h]
      exact ⟨⟨⟨pa.1,by change i<R;omega⟩,.inr (by rwa [a]),atV.trans_lt w⟩,atV⟩
    have correct : Allowed R s A := by
      intro x hx
      simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals refine ⟨by dsimp only;decide,?_⟩;intro u eq
      · exact slot u eq 0 (by decide)
      · exact slot u eq 1 (by decide)
      · exact slot u eq 2 (by decide)
      · exact slot u eq 3 (by decide)
      · exact slot u eq 4 (by decide)
      · exact slot u eq 4 (by decide)
      · exact slot u eq 5 (by decide)
      · exact slot u eq 6 (by decide)
      · exact read u eq (startField which) src (by omega) (by omega) hsrc (by omega)
      · have begin:=read u eq (startField which) src (by omega) (by omega) hsrc (by omega)
        have end_:=read u eq (startField which+1) n (by omega) (by omega) hn (by omega)
        exact ⟨⟨begin.1,by exact ⟨by change 6<R;omega,end_.1⟩⟩,by change _+6*_=src+6*n;rw [begin.2,end_.2]⟩
    obtain ⟨di,doo,frame⟩:=valuesKeep A s
    have un : (A.map Prod.fst).Nodup := by change ([40,41,42,43,35,57,59,60,30,29]:List ℕ).Nodup;decide
    have get (i : ℕ) (e : Expr) (x : ℕ) (h:(i,e,x)∈A) : d.mem i=x := loaded A s un h
    have keep (i:ℕ) (h:i∉NativePermanentSideArguments.changed) : d.mem i=s.mem i := by
      apply frame i
      intro x hx eq
      apply h
      have mem : i∈A.map Prod.fst := List.mem_map.mpr ⟨x,hx,eq⟩
      simp [A] at mem
      simp [NativePermanentSideArguments.changed]
      tauto
    exact ⟨d,evalPlan A correct _ (fun _ _=>rfl),⟨get 40 (field 0) _ (by simp [A]),get 41 (field 1) _ (by simp [A]),
      get 42 (field 2) _ (by simp [A]),get 43 (field 3) _ (by simp [A]),get 35 (field 4) _ (by simp [A]),get 57 (field 4) _ (by simp [A]),
      get 59 (field 5) _ (by simp [A]),get 60 (field 6) _ (by simp [A]),get 30 (loadWord (startField which)) _ (by simp [A]),
      get 29 (loadWord (startField which)+6*loadWord (startField which+1)) _ (by simp [A])⟩,di,doo,keep⟩
  · intro x
    cases x <;> dsimp [NativePermanentSideArguments.program,NativePermanentSideArguments.args,assigns,field,NativePermanentSideArguments.addr,loadWord,Cmd.room,Expr.need,startField,patchBase,header] <;> decide
