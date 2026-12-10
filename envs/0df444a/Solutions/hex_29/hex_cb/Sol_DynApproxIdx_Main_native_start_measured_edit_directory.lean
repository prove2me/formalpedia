-- Prove2me | solution 1 for DynApproxIdx.Main.native_start_measured_edit_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:39:53.097988+00:00
-- url     : https://prove2.me/submissions/51fe1478-8e6c-401d-945e-4d23530f4cd4

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
import Theorems.hex_a5.hex_c3.Thm_DynApproxIdx_Main_native_canonical_base_edit_ingress
open DynBrooks DynApproxIdx.Main RangeTree.RAM DirectoryParseRepair NativeLetterIngress NativeNumericFormation NativePatchRelay SignatureArena OrderedNameTable NativeStartEditDirectory
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000

private theorem keepHigh (s d : NatState) (p B R top : ℕ) (x : Option Bin)
    (h : rootAt B R top s p x) (hi : highAt s p x) (same : ∀j,160≤j → d.mem j=s.mem j) :
    rootAt B R top d p x ∧ highAt d p x := by
  cases x with
  | none => exact ⟨h,trivial⟩
  | some t =>
    change placed B R top s.mem p t at h
    change ∀j∈SignatureProvenance.roots s.mem p t,160<j at hi
    change placed B R top d.mem p t ∧ ∀j∈SignatureProvenance.roots d.mem p t,160<j
    induction t generalizing p with
    | tip k id =>
      have lo : 160<p:=hi p (Finset.mem_singleton_self _)
      refine ⟨⟨h.1,h.2.1,?_,h.2.2.2⟩,by simpa [SignatureProvenance.roots] using lo⟩
      intro i
      rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega)]
      exact h.2.2.1 i
    | fork ar a b ia ib =>
      have lo : 160<p:=hi p (Finset.mem_insert_self ..)
      have pa := ia _ h.2.2.2.1 (fun _ hj=>hi _ (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hj))))
      have pb := ib _ h.2.2.2.2 (fun _ hj=>hi _ (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr hj))))
      have hl := same (p+5) (by omega)
      have hr := same (p+6) (by omega)
      refine ⟨⟨h.1,h.2.1,?_,by rw [hl];exact pa.1,by rw [hr];exact pb.1⟩,?_⟩
      · intro i;rw [same _ (by omega),hl,hr];exact h.2.2.1 i
      · intro j hj
        simp only [SignatureProvenance.roots,hl,hr,Finset.mem_insert,Finset.mem_union] at hj
        rcases hj with rfl|ha|hb
        · exact lo
        · exact pa.2 j ha
        · exact pb.2 j hb

private theorem regStore {R dst src x : ℕ} (u : NatState) (bound : dst<R) (heap : 128≤dst)
    (srcLo : src<64) (v : u.mem src=x) (small : x<R) :
    BEval R (.store (.lit dst) (reg src)) u 1 (u.put dst x) := by
  have run : BEval R (.store (.lit dst) (reg src)) u 1 _ := .store bound (.inr heap) ⟨.inl srcLo,v.trans_lt small⟩
  have eval' : (reg src).eval u.mem=x := v
  have addr : (.lit dst : Expr).eval u.mem=dst := rfl
  simpa only [eval',addr] using run

private theorem setup (R i r n m : ℕ) (u : NatState) (cap : 160 < R) (pos : i<R) (row : r<R)
    (old : n<R) (new : m<R) (ui : u.mem 45=i) (ur : u.mem 59=r) (un : u.mem 60=n) (um : u.mem 61=m) :
    ∃ d,BEval R controls u 5 d ∧ d.mem passCell=0 ∧ d.mem cutCell=i ∧ d.mem removeCell=n ∧ d.mem arrayCell=r ∧ d.mem lengthCell=m ∧
      d.input=u.input ∧ d.output=u.output ∧ ∀j,j∉writes → d.mem j=u.mem j := by
  let a:=u.put passCell 0
  let b:=a.put cutCell i
  let c:=b.put removeCell n
  let f:=c.put arrayCell r
  let d:=f.put lengthCell m
  have s0 : BEval R (.store (.lit passCell) 0) u 1 a := .store (by change 142<R;omega) (.inr (by change 128≤passCell;decide)) (by change 0<R;omega)
  have h1 : a.mem 45=i := ui
  have h2 : b.mem 60=n := un
  have h3 : c.mem 59=r := ur
  have h4 : f.mem 61=m := um
  have s1 : BEval R (.store (.lit cutCell) (reg 45)) a 1 b := regStore a (by change 145<R;omega) (by decide) (by decide) h1 pos
  have s2 : BEval R (.store (.lit removeCell) (reg 60)) b 1 c := regStore b (by change 146<R;omega) (by decide) (by decide) h2 old
  have s3 : BEval R (.store (.lit arrayCell) (reg 59)) c 1 f := regStore c (by change 147<R;omega) (by decide) (by decide) h3 row
  have s4 : BEval R (.store (.lit lengthCell) (reg 61)) f 1 d := regStore f (by change 148<R;omega) (by decide) (by decide) h4 new
  refine ⟨d,.seq s0 (.seq s1 (.seq s2 (.seq s3 s4))),?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp [d,f,c,b,a,NatState.put,passCell,cutCell,removeCell,arrayCell,lengthCell]
  · simp [d,f,c,b,a,NatState.put,passCell,cutCell,removeCell,arrayCell,lengthCell]
  · simp [d,f,c,b,a,NatState.put,passCell,cutCell,removeCell,arrayCell,lengthCell]
  · simp [d,f,c,b,a,NatState.put,passCell,cutCell,removeCell,arrayCell,lengthCell]
  · simp [d,f,c,b,a,NatState.put,lengthCell]
  · intro j hj
    simp only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [d,f,c,b,a,NatState.put,Function.update_of_ne hj.1,Function.update_of_ne hj.2.1,
      Function.update_of_ne hj.2.2.1,Function.update_of_ne hj.2.2.2.1,Function.update_of_ne hj.2.2.2.2]

private theorem noWrite {j : ℕ} (h : 160≤j) : j∉writes := by
  simp [writes,passCell,cutCell,removeCell,arrayCell,lengthCell];omega

theorem solution : NativeStartEditDirectory.Spec := by
  refine ⟨?_,native_canonical_base_edit_ingress.2,?_⟩
  · intro R B top wb bo bn row rb p i t L e base T s h bo0 bn0
    obtain ⟨n,k,u,L',time,words,exec,ui,uo,m⟩:=native_canonical_base_edit_ingress.1 R B top wb (middle e bo bn) row rb p i t L e base T s h
    obtain ⟨floor,_,_,sourceFit,widthFit,midFit,rowFit,rawFit⟩:=h.limits
    have cap : 160<R := by omega
    have pos : i<R := by
      have valid : i≤T.length := by cases e <;> first | exact h.valid | exact Nat.le_of_lt h.valid
      exact Nat.lt_of_le_of_lt valid h.below
    have old : e.oldLength<R := by cases e <;> simp [Edit.oldLength] <;> omega
    have new : e.newLength<R := by cases e <;> simp [Edit.newLength] <;> omega
    obtain ⟨d,run,pass,cut,remove,point,size,di,doo,frame⟩:=setup R i row e.oldLength e.newLength u cap pos (by omega) old new m.rank m.descriptor.1 m.oldLength m.newLength
    have same : ∀j,160≤j → d.mem j=u.mem j := fun j hj=>frame j (noWrite hj)
    have dictionary := keepHigh u d (u.mem 137) _ _ _ _ m.dictionary m.dictHigh same
    have root : d.mem 137=u.mem 137 := frame _ (by decide)
    have bo1 : u.mem DualPatchFringes.oldMiddle=bo := by
      refine (m.heap _ (by decide) (by decide) (by decide) (by decide) ?_ ?_ (.inl ?_) (.inl ?_) (.inl ?_)).trans bo0
      all_goals unfold DualPatchFringes.oldMiddle; omega
    have bn1 : u.mem DualPatchFringes.newMiddle=bn := by
      refine (m.heap _ (by decide) (by decide) (by decide) (by decide) ?_ ?_ (.inl ?_) (.inl ?_) (.inl ?_)).trans bn0
      all_goals unfold DualPatchFringes.newMiddle; omega
    have mid : wordsAt d.mem (middle e bo bn) (tokenRow (u.mem 56)) := fun j hj=>(same _ (by omega)).trans (m.middle.2 j hj)
    have letterWidth : spelling L' (u.mem 56)=1 := by
      simp [spelling,m.named,ParseSymbol.spell]
    refine ⟨n+5,k,u,d,L',by omega,words,.seq exec run,di.trans ui,doo.trans uo,?_⟩
    refine ⟨m,⟨pass,cut,remove,point,size⟩,⟨(frame _ (by decide)).trans bo1,(frame _ (by decide)).trans bn1,?_,?_⟩,
      fun j hj=>(same _ (by omega)).trans (m.descriptor.2 j hj),by rw [root];exact dictionary.1,by rw [root];exact dictionary.2,
      fun j a h=>(same _ (by omega)).trans (m.widths _ _ h),fun j a h=>(same _ (by omega)).trans (m.inverse _ _ h),frame⟩
    · cases e with
      | insertion a => simp [NativeStartEditDirectory.before,Edit.oldLength,source,wordsAt]
      | deletion => simpa [NativeStartEditDirectory.before,Edit.oldLength,source,triple,letterWidth,tokenRow,middle] using mid
    · cases e with
      | insertion a => simpa [NativeStartEditDirectory.after,Edit.newLength,source,triple,letterWidth,tokenRow,middle] using mid
      | deletion => simp [NativeStartEditDirectory.after,Edit.newLength,source,wordsAt]
  · dsimp [controls,Cmd.room,Expr.need,passCell,cutCell,removeCell,arrayCell,lengthCell];decide
