-- Prove2me | solution 1 for DynApproxIdx.Main.uniform_hat_shift_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:40:26.915848+00:00
-- url     : https://prove2.me/submissions/2824ee6a-c118-41b3-a76e-b740b282cba2

import Theorems.hex_7f.hex_e7.Thm_DynApproxIdx_Main_single_symbol_hat_boundaries
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private abbrev vol (s : W) := (fragmentSpelling s).length
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by simp [vol,fragmentSpelling]

private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih


private theorem owner_mono (s : W) {a b : ℕ} (h : a ≤ b) : fragmentOwner s a ≤ fragmentOwner s b := by
  induction s generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    by_cases small : a<x.spell.length
    · simp [fragmentOwner,small]
    · have large : ¬b<x.spell.length := by omega
      simpa [fragmentOwner,small,large] using ih (Nat.sub_le_sub_right h x.spell.length)

private theorem path_spelling (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (bound : n ≤ ops.length) :
    fragmentSpelling (L (lv+n))=fragmentSpelling (L lv) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    rfl
  | cons op ops ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have later := ih (lv+1) n path.2 (by simpa using bound)
      have step : fragmentSpelling (L (lv+1))=fragmentSpelling (L lv) := by rw [path.1,pass_spelling]
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using later.trans step

private theorem raw_bounds (w : W) (p : ℕ) (valid : p<vol w) :
    vol (w.take (fragmentOwner w p)) ≤ p ∧ p < vol (w.take (fragmentOwner w p+1)) := by
  induction w generalizing p with
  | nil => simp at valid
  | cons x xs ih =>
    by_cases first : p<x.spell.length
    · simp [fragmentOwner,first]
    · have h : p-x.spell.length<vol xs := by rw [vc] at valid; omega
      have bounds := ih _ h
      rw [fragmentOwner,if_neg first]
      have form (i : ℕ) : (x::xs).take (1+i)=x::xs.take i := by rw [Nat.add_comm]; rfl
      rw [form,Nat.add_assoc,form,vc,vc]
      omega

private theorem cut_word {α : Type} (p w b : List α) (l n : ℕ) (h : l+n ≤ w.length) :
    ((p++w++b).drop (p.length+l)).take n=(w.drop l).take n := by
  rw [List.append_assoc,←List.drop_drop,List.drop_left,List.drop_append_of_le_length (by omega : l ≤ w.length)]
  exact List.take_append_of_le_length (by simp [List.length_drop]; omega)

private theorem repeated_window (pre Q post : List ℕ) (n i m : ℕ)
    (cap : i+m ≤ (List.replicate n Q).flatten.length) :
    let T:=pre++(List.replicate (n+1) Q).flatten++post
    frag T (pre.length+i+Q.length) (pre.length+i+m+Q.length)=frag T (pre.length+i) (pre.length+i+m) := by
  let center:=(List.replicate n Q).flatten
  let T:=pre++(List.replicate (n+1) Q).flatten++post
  have front : T=pre++center++(Q++post) := by simp [T,center,List.replicate_succ',List.append_assoc]
  have after : T=(pre++Q)++center++post := by simp [T,center,List.replicate_succ,List.append_assoc]
  change frag T _ _=frag T _ _
  conv_lhs => rw [after]
  conv_rhs => rw [front]
  have gap1 : pre.length+i+m+Q.length-(pre.length+i+Q.length)=m := by omega
  have gap0 : pre.length+i+m-(pre.length+i)=m := by omega
  have start : pre.length+i+Q.length=(pre++Q).length+i := by simp; omega
  rw [frag,frag,gap1,gap0,start,cut_word _ _ _ _ _ cap,cut_word _ _ _ _ _ cap]

private theorem tokens_uniform (w : W) (l len : ℕ) (x : ParseSymbol) (endpos : l+len ≤ w.length)
    (all : ∀ i, l ≤ i → i<l+len → w[i]?=some x) :
    (w.drop l).take len=List.replicate len x := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have ix : l+j<w.length := by simp at hj;omega
  have tag := all (l+j) (by omega) (by simp at hj;omega)
  simpa only [List.getElem_take,List.getElem_drop,List.getElem_replicate] using (List.getElem?_eq_some_iff.mp tag).choose_spec

private theorem uniform_shift (w : W) (a n : ℕ) (x : ParseSymbol) (nn : 0<n) (limit : a+n ≤ vol w)
    (all : ∀ i, fragmentOwner w a ≤ i → i ≤ fragmentOwner w (a+(n-1)) → w[i]?=some x)
    (after : w[fragmentOwner w (a+(n-1))+1]?=some x) :
    a+n+x.spell.length ≤ vol w ∧
    frag (fragmentSpelling w) (a+x.spell.length) (a+n+x.spell.length)=frag (fragmentSpelling w) a (a+n) := by
  let l:=fragmentOwner w a
  let r:=fragmentOwner w (a+(n-1))
  let times:=r-l+1
  have lr : l ≤ r := owner_mono _ (by omega : a ≤ a+(n-1))
  have rin : r+1<w.length := (List.getElem?_eq_some_iff.mp after).choose
  have atRight : l+times=r+1 := by omega
  have cap : l+(times+1) ≤ w.length := by omega
  have each (i : ℕ) (low : l ≤ i) (hi : i<l+(times+1)) : w[i]?=some x := by
    by_cases n : i=r+1
    · exact n ▸ after
    · exact all _ low (by omega)
  have run := tokens_uniform w l (times+1) x cap each
  have run0 := tokens_uniform w l times x (by omega) (fun i low hi => all i low (by omega))
  let head:=w.take l
  let tail:=w.drop (l+(times+1))
  let preWord:=fragmentSpelling head
  let suffix:=fragmentSpelling tail
  have shape : w=head++List.replicate (times+1) x++tail := by
    change w=w.take l++List.replicate (times+1) x++w.drop (l+(times+1))
    rw [←run,←List.take_add,List.take_append_drop]
  have prefix_end : w.take (r+1)=head++List.replicate times x := by rw [←atRight,List.take_add,run0]
  have left := (raw_bounds w a (by omega)).1
  have right := (raw_bounds w (a+(n-1)) (by omega)).2
  change vol head ≤ a at left
  change a+(n-1)<vol (w.take (r+1)) at right
  rw [prefix_end,va,vr] at right
  have hspan : a+n ≤ preWord.length+times*x.spell.length := by change _ ≤ vol head+_; omega
  have delta : preWord.length+(a-preWord.length)=a := by change vol head+(a-vol head)=a; omega
  have words : fragmentSpelling w=preWord++(List.replicate (times+1) x.spell).flatten++suffix := by
    conv_lhs => rw [shape]
    simp [preWord,suffix,fragmentSpelling,List.flatMap_replicate]
  have capacity : a-preWord.length+n ≤ (List.replicate times x.spell).flatten.length := by simp; omega
  have shift := repeated_window preWord x.spell suffix times (a-preWord.length) n capacity
  dsimp only at shift
  rw [delta,←words] at shift
  refine ⟨?_,shift⟩
  change _ ≤ (fragmentSpelling w).length
  rw [words]; simp only [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate_nat,Nat.succ_mul];omega

private theorem depth_le (w : W) (ops : List FragmentPass) : fragmentLevel w ops ≤ ops.length := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    rw [fragmentLevel]
    split
    · exact Nat.zero_le _
    · have r := ih (retainedFragment op w); simp; omega


theorem solution (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X < alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      let text := A++X++B
      (StiffenerRunSplit P X A (PL v) (TL v) PS TS alpha ∨
        (∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          frag text start (start+X.length)=X ∧ start∈Occ k P text) ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, (PL v)[i]?=some x) ∧ (∀ i∈TS, (TL v)[i]?=some x) ∧
          let first:=fragmentOwner (TL v) A.length
          let last:=fragmentOwner (TL v) (A.length+(X.length-1))
          (TL v)[last+1]?=some x ∧ (∃ i, first ≤ i ∧ i ≤ last ∧ (TL v)[i]?≠some x) ∧
          alpha ≤ last-first+1 ∧ ∀ j<alpha, (TL v)[first+j]?=some x ∧ (TL v)[last-j]?=some x) := by
  obtain ⟨J,T,len,sj,st,jv,tv,count,align,_ps,ts,res⟩ :=
    single_symbol_hat_boundaries P X A B k v alpha I ops PL TL part hk cost pp tp p0 t0 pf tf radius
  refine ⟨J,T,len,sj,st,jv,tv,count,align,?_⟩
  rcases res with answer | ⟨x,positive,short,pu,tu,next,rest⟩
  · exact Or.inl answer
  right
  let w:=TL v
  let text:=A++X++B
  let first:=fragmentOwner w A.length
  let last:=fragmentOwner w (A.length+(X.length-1))
  by_cases all : ∀ i, first ≤ i → i ≤ last → w[i]?=some x
  · left
    have boundv : v ≤ ops.length := by
      have a := part.2.2.1 0 (by omega)
      rw [←a]; exact depth_le _ _
    have spelled : fragmentSpelling w=text := by
      have path := path_spelling TL 0 v ops tp boundv
      rw [Nat.zero_add,t0] at path
      simpa [w,text,fragmentSpelling,List.flatMap_map,Function.comp_def,ParseSymbol.spell] using path
    have positiveX : 0<X.length := by
      obtain ⟨i,im⟩ := ts
      obtain ⟨t,tin,_⟩ := Finset.mem_biUnion.mp im
      have mem : t∈T := List.mem_toFinset.mp tin
      have l := st.1 _ mem
      have h := tv _ mem
      omega
    have room : A.length+X.length ≤ vol w := by change _ ≤ (fragmentSpelling w).length; rw [spelled]; simp [text]
    obtain ⟨avail,equal⟩ := uniform_shift w A.length X.length x positiveX room all next
    change _ ≤ (fragmentSpelling w).length at avail
    rw [spelled] at avail equal
    have original : frag text A.length (A.length+X.length)=X := by simp [text,frag,List.append_assoc]
    let dest:=A.length+x.spell.length
    have eq : frag text dest (dest+X.length)=X := by
      rw [show dest+X.length=A.length+X.length+x.spell.length by dsimp [dest];omega,equal,original]
    have fit : dest+X.length ≤ text.length := by dsimp [dest];omega
    exact ⟨dest,by dsimp [dest];omega,by dsimp [dest];omega,fit,eq,
      by
        change dest ≤ text.length ∧ ∃ e, dest ≤ e ∧ e ≤ text.length ∧ ed P (frag text dest e) ≤ k
        exact ⟨by omega,dest+X.length,by omega,fit,by rw [eq]; exact cost⟩⟩
  · right
    push Not at all
    rcases rest with yes | ends
    · obtain ⟨j,valid,bound,miss⟩ := all
      exact False.elim (miss (yes j valid bound))
    · exact ⟨x,positive,short,pu,tu,next,all,ends⟩
