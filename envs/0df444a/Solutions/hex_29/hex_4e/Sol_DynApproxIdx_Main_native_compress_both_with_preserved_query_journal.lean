-- Prove2me | solution 1 for DynApproxIdx.Main.native_compress_both_with_preserved_query_journal
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:58:43.163817+00:00
-- url     : https://prove2.me/submissions/3c708837-a5f7-4481-bafb-df28476a9aff

import Definitions.hex_cb.hex_72.Def_DynApproxIdx_Main_NativeExecuteJournaledPair
import Theorems.hex_5a.hex_c1.Thm_DynApproxIdx_Main_native_execute_both_substring_fringes
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM
open NativeSubstringArmExecution NativeSubstringPassInput NativeSubstringCompression NativeSubstringJobPair NativeExecuteJournaledPair
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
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
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


private theorem putEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem regVal {R i v : ℕ} (s : NatState) (tiny : i<64) (eq : s.mem i=v) (fit : v<R) : V R s (reg i) v :=
  ⟨⟨Or.inl tiny,eq.trans_lt fit⟩,eq⟩

open NativeWeightedRunFormation
private theorem keepHandles (s d : NatState) (p : ℕ) (xs : List ℕ) (lo:128 ≤ p) (h:Handles s.mem p xs)
    (same : ∀j,128 ≤ j → d.mem j=s.mem j) : Handles d.mem p xs := by
  induction xs generalizing p with
  | nil=>trivial
  | cons x xs ih=>exact ⟨(same _ (by omega)).trans h.1,ih _ (by omega) h.2⟩
private theorem freshReady (R : ℕ) (a : Invocation) (s d : NatState) (h:a.ready R s)
    (same : ∀j,128 ≤ j → d.mem j=s.mem j) (h62:d.mem 62=s.mem 62) (h63:d.mem 63=s.mem 63) : a.ready R d := by
  obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,r62,r63,rec,⟨root,hw,tree⟩,
    lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,bits,fit⟩:=h
  have dt:=optTransport _ (s.put 50 root) (d.put 50 root) 50 50 tree le_rfl (by simp [NatState.put])
    (fun i near _=>by rw [putEq _ _ _ _ (by omega),putEq _ _ _ _ (by omega),same _ near])
  have inst:=arrChange rec (m':=d.mem) (fun i near _=>same i (by omega))
  have words:=arrChange hw (m':=d.mem) (fun i near _=>same i (by omega))
  have good2:=good
  obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=good2
  have tables (p : Packet) (hit:p∈a.job.plan.items) := And.intro
    ((same (a.job.plan.widthBase+p.1) (by omega)).trans (plane p hit).1)
    ((same (a.job.plan.sideBase+p.1) (by omega)).trans (plane p hit).2)
  exact ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,h62.trans r62,h63.trans r63,inst,⟨root,words,dt⟩,
    lp,rp,la,rb,lr,rr,le,re,keepHandles _ _ _ _ leftLow lh same,keepHandles _ _ _ _ rightLow rh same,tables,model,widths,bits,fit⟩


open NativeWeightedRunFormation

open NativeWeightedRunFormation
private theorem rows_repeat (x n : ℕ) (xs : List ℕ) :
    rows (List.replicate (n+1) x ++ xs) =
      match rows xs with
      | [] => [(x,n+1)]
      | (y,k)::ys => if x=y then (x,k+(n+1))::ys else (x,n+1)::(y,k)::ys := by
  induction n with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,rows];rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,rows,ih]
    cases prev : rows xs with
    | nil => simp
    | cons h tail =>
      obtain ⟨y,k⟩:=h
      by_cases eq : x=y <;> simp [eq,Nat.add_assoc]

private theorem diffLen (x : NativeWeightedRunFormation.Block) (bs : List NativeWeightedRunFormation.Block) (positive : 0<x.2) :
    (runItems (expand bs)).length≤(runItems (expand (x::bs))).length ∧
    (runItems (expand (x::bs))).length≤(runItems (expand bs)).length+1 := by
  obtain ⟨id,m⟩ := x
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by exact Nat.ne_of_gt positive)
  simp only [runItems,List.length_map]
  change (rows (expand bs)).length ≤ (rows (List.replicate (n+1) id ++ expand bs)).length ∧ (rows (List.replicate (n+1) id ++ expand bs)).length ≤ (rows (expand bs)).length+1
  rw [rows_repeat]
  cases prev : rows (expand bs) with
  | nil => simp
  | cons h more =>
    obtain ⟨y,k⟩:=h
    by_cases eq : id=y <;> simp [eq]


private theorem lengthBound (bs : List NativeWeightedRunFormation.Block) (pos : ∀ b∈bs,0<b.2) : (runItems (expand bs)).length≤bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have le := (diffLen b bs (pos b (by simp))).2
    have := ih (fun z hz => pos z (by simp [hz]))
    simp only [List.length_cons];omega

private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem rowCount (j : Job) (positive : ∀p∈j.plan.items,0<p.2) : j.rows.length≤j.n := by
  obtain ⟨g,mode,B,top,last,w,side,t⟩:=j
  cases mode with
  | runs => exact lengthBound g.items positive
  | pairs => simpa only [Job.rows,Job.n,Job.ids,items,NativeSubstringCompression.text,List.length_map] using half_length side (g.items.map Prod.fst)

private theorem keepOutput {R words : ℕ} (a : Invocation) (s d : NatState) (L : List ParseSymbol) (out:a.output R words L s)
    (keep : ∀j,128 ≤ j → d.mem j=s.mem j) (root:d.mem 50=s.mem 50) (pos:d.mem 61=s.mem 61)
    (low:128 ≤ a.header) (bufLow:128 ≤ s.mem 61) : a.output R words L d := by
  obtain ⟨pre,model,spelled,lim,spans',h3,h4,h7,h8,sz,buf,tree⟩:=out
  have placement:=optTransport _ s d 50 50 tree le_rfl root (fun j near _=>keep j near)
  have outBuf : wordsAt d.mem (d.mem 61) (named a.job.w a.job.t a.job.rows) := by
    rw [pos];exact arrChange buf (fun j near _=>keep j (by omega))
  exact ⟨pre,model,spelled,lim,spans',(keep _ (by omega)).trans h3,(keep _ (by omega)).trans (h4.trans root.symm),
    (keep _ (by omega)).trans (h7.trans pos.symm),(keep _ (by omega)).trans h8,by rw [pos];exact sz,outBuf,placement⟩

theorem solution : NativeExecuteJournaledPair.Spec := by
  refine ⟨?_,?_⟩
  · intro R topLog b s ready ptr lim
    let u:=s.put 18 topLog
    have copyU (i : ℕ) (no:i≠18) : u.mem i=s.mem i := putEq _ _ _ _ no
    have start : BEval R NativeExecuteJournaledArm.save s 1 u := by
      change BEval _ _ _ _ (s.put 18 topLog);rw [←ptr];exact .set ⟨Or.inl (by decide),ptr.trans_lt lim⟩
    obtain ⟨layout,l,r⟩:=ready
    let l' := freshReady R b.left s u l (fun i lo=>copyU i (by omega)) (copyU _ (by decide)) (copyU _ (by decide))
    have modU (i : ℕ) (no:i≠18) : (u.put 62 b.right.instruction).mem i=(s.put 62 b.right.instruction).mem i := by
      by_cases eq:i=62
      · subst i;simp [NatState.put]
      · rw [putEq _ _ _ _ eq,putEq _ _ _ _ eq,copyU _ no]
    let r' := freshReady R b.right (s.put 62 b.right.instruction) (u.put 62 b.right.instruction) r
      (fun i lo=>modU i (by omega)) (modU _ (by decide)) (modU _ (by decide))
    obtain ⟨k,wl,wr,pos,v,z,L,L',kt,wt,tr,first,whereStart,second,p9,p10,leftBuf,zi,zo,frame⟩:=
      native_execute_both_substring_fringes.1 R b u ⟨layout,l',r'⟩
    let a:=NativeSubstringJobPair.advance b.right (pack b.left.job.t b.left.job.rows).2 L (b.left.job.top+wl) pos
    change a.output R wr L' z at second
    have bLay:=layout
    obtain ⟨headers,_,_,_,_,_,_,_,dstEq,_,_,_,_,_,_,_⟩:=bLay
    obtain ⟨_,_,_,_,_,_,_,_,top,hl,_,_,_,_,heap,space,_⟩:=l
    have hd : 128 ≤ b.left.header := by omega
    obtain ⟨_,_,_,_,_,_,_,_,rtop,_,_,_,_,_,rheap,rspace,_⟩:=r
    have dLow : 128 ≤ b.left.job.plan.dst := by omega
    have startBound : 128 ≤ pos := by
      have len := first.2.2.2.2.2.2.2.2.2.1
      change v.mem 61+6*b.left.job.rows.length=b.left.job.last at len
      have positive:=l'.2.2.2.2.2.1
      have rn:=rowCount b.left.job (fun x hx=>(positive x hx).1)
      omega
    have endBound : 128 ≤ z.mem 61 := by
      have positive:=r'.2.2.2.2.2.1
      have rn:=rowCount a.job (fun x hx=>(positive x hx).1)
      change a.job.rows.length≤b.right.job.n at rn
      have len := second.2.2.2.2.2.2.2.2.2.1
      change z.mem 61+6*a.job.rows.length=pos at len
      have rs:=layout.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change b.right.job.plan.dst+9*(b.left.job.n+b.right.job.n)≤b.left.job.last at rs
      have lenL := first.2.2.2.2.2.2.2.2.2.1
      change v.mem 61+6*b.left.job.rows.length=b.left.job.last at lenL
      have lp:=l'.2.2.2.2.2.1
      have lrn:=rowCount b.left.job (fun x hx=>(lp x hx).1)
      omega
    have kept18 : z.mem 18=topLog := (frame 18 (by decide) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans (by simp [u,NatState.put])
    let d:=z.put 60 topLog
    have reload : BEval R NativeExecuteJournaledArm.reload z 1 d := by
      change BEval _ _ _ _ (z.put 60 topLog);rw [←kept18];exact .set ⟨Or.inl (by decide),kept18.trans_lt lim⟩
    have sameD (i : ℕ) (nr:i≠60) : d.mem i=z.mem i := putEq _ _ _ _ nr
    have high (i : ℕ) (large:128 ≤ i) := sameD i (by omega)
    have headerA : 128 ≤ a.header := by change 128 ≤ b.right.header;omega
    refine ⟨1+(k+1),wl,wr,pos,v,d,L,L',by omega,wt,.seq start (.seq tr reload),first,whereStart,
      keepOutput a z d L' second high (sameD _ (by decide)) (sameD _ (by decide)) headerA endBound,
      (high _ (by omega)).trans p9,(high _ (by omega)).trans p10,arrChange leftBuf (fun i near _=>high i (by omega)),
      by simp [d,NatState.put],zi,zo,?_⟩
    intro i clear A B C
    have n18 : i≠18 := fun eq=>clear (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have n60 : i≠60 := fun eq=>clear (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
    have nr : i∉insert 62 NativeSubstringArmExecution.changed := by
      simp only [NativeExecuteJournaledArm.touched,Finset.mem_insert,not_or] at clear ⊢
      exact ⟨clear.1,clear.2.2.2⟩
    exact (sameD i n60).trans ((frame i nr A B C).trans (copyU i n18))
  · intro mode
    refine ⟨by simp [NativeExecuteJournaledArm.save,Cmd.room,Expr.need],native_execute_both_substring_fringes.2 mode,by simp [NativeExecuteJournaledArm.reload,Cmd.room,Expr.need]⟩
