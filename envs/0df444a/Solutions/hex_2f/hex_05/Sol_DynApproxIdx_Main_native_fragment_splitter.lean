-- Prove2me | solution 1 for DynApproxIdx.Main.native_fragment_splitter
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:46:11.187096+00:00
-- url     : https://prove2.me/submissions/8fbc47c3-cf96-4e45-911f-4c268f347777

import Definitions.hex_ec.hex_67.Def_DynApproxIdx_Main_NativeFragmentSplit
open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFragmentSplit

open DynApproxIdx.Main.NativeFragmentEndpoint (Frontier words nameWord depth)
open DynApproxIdx.Main.NativeContextRead (treeAt word)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (Bin pointer cell)
open DynApproxIdx.Main.NativeParseInfo (kind)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private def Frame (q : ℕ) (s t : NatState) :=
  t.input=s.input ∧ t.output=s.output ∧
    ∀ j, j ∉ scratch → (j<q+10 ∨ q+19≤j) → t.mem j=s.mem j

private theorem Frame.trans {q : ℕ} {s t u : NatState} (h : Frame q s t) (g : Frame q t u) :
    Frame q s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun j a b => (g.2.2 j a b).trans (h.2.2 j a b)⟩

private theorem Frame.heap {q : ℕ} {s t : NatState} (h : Frame q s t) {i : ℕ}
    (a : 128 ≤ i) (b : i < q) : t.mem i = s.mem i := by
  apply h.2.2 i _ (.inl (by omega))
  simp [scratch,
    NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
  omega

private theorem tree_frame {R C q : ℕ} {s t : NatState} {f : Bin → NativeParseInfo.Summary}
    {p : ℕ} {a : Bin} (frame : Frame q s t) (old : treeAt R C q f s.mem p a) :
    treeAt R C q f t.mem p a := by
  induction a generalizing p with
  | tip =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,rest⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,rest⟩
    intro i bound
    have le : i < 9 := bound
    rw [frame.heap (by omega) (by omega)]
    exact st i bound
  | fork _ a b l r =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,ct,sz,al,ar⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,ct,sz,?_,?_⟩
    · intro i bound
      have le : i < 9 := bound
      rw [frame.heap (by omega) (by omega)]
      exact st i bound
    · rw [frame.heap (by omega) (by omega)]
      exact l al
    · rw [frame.heap (by omega) (by omega)]
      exact r ar

private theorem Frame.put {q : ℕ} {s : NatState} {i : ℕ} (v : ℕ) (hi : i ∈ scratch) :
    Frame q s (s.put i v) := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj _
  exact Function.update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi)) _ _

open DynApproxIdx.Main.NativeFragmentEndpoint (descriptor cut NativeEndpointSpec)
private theorem Frame.front {R C q p : ℕ} {s t : NatState} {op decode name tree}
    (f : Frame q s t) (h : Frontier R C q op decode name s.mem p tree) :
    Frontier R C q op decode name t.mem p tree := by
  cases tree with
  | none => trivial
  | some _ => exact ⟨tree_frame f h.1,h.2⟩

private theorem Frame.fixed {q : ℕ} {s t : NatState} (f : Frame q s t) (hq : 128≤q)
    (i : ℕ) (hi : i=36 ∨ i=37 ∨ i=44 ∨ i=46 ∨ i=50) : t.mem i=s.mem i := by
  apply f.2.2 i _ (.inl (by omega))
  simp [scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
  omega

private theorem endpoint_frame {q : ℕ} {s t : NatState} (hq : 128≤q)
    (inp : t.input=s.input) (out : t.output=s.output)
    (fr : ∀ j,j∉NativeFragmentEndpoint.scratch → (j<q+10 ∨ q+19≤j) → t.mem j=s.mem j) :
    Frame q s t ∧ ∀ j, j=45 ∨ 51≤j ∧ j≤54 → t.mem j=s.mem j := by
  refine ⟨⟨inp,out,fun j h => fr j (fun e => h (Finset.mem_union_left _ e))⟩,?_⟩
  intro j hj
  apply fr j _ (.inl (by omega))
  simp [NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
  omega

private theorem subE (a b : Expr) : a-b = Expr.bin .sub a b := rfl
private theorem mulE (a b : Expr) : a*b = Expr.bin .mul a b := rfl
private theorem subN (a b : ℕ) : Nat.sub a b = a-b := rfl
private theorem mulN (a b : ℕ) : Nat.mul a b = a*b := rfl
private theorem minN (a b : ℕ) : Nat.min a b = min a b := rfl

private theorem left_exec {R q : ℕ} {s : NatState} (hr : 1<R)
    (a : s.mem 45<R) (b : s.mem 50<R) (c : s.mem 47<R) (d : s.mem 48<R) (e : s.mem 49<R) :
    ∃ t, BEval R saveLeft s 5 t ∧ Frame q s t ∧
      t.mem 51=min (s.mem 50-s.mem 45) (s.mem 48) ∧
      t.mem 52=min 1 (t.mem 51)*s.mem 47 ∧ t.mem 53=s.mem 49 ∧ t.mem 54=s.mem 45 ∧ t.mem 45=s.mem 50 := by
  unfold saveLeft
  simp only [assigns]
  refine ⟨_,Executes.seq (m:=1) (n:=4) (.set ?_) (.seq (m:=1) (n:=3) (.set ?_)
    (.seq (m:=1) (n:=2) (.set ?_) (.seq (m:=1) (n:=1) (.set ?_) (.seq (.set ?_) (.skip _))))),?_,?_⟩
  case refine_6 =>
    repeat' first | exact Frame.put _ (by simp [scratch])
                  | refine Frame.trans ?_ (Frame.put _ (by simp [scratch]))
  all_goals simp [trimName,emin,subE,mulE,Expr.small,Expr.eval,Op.nat,subN,mulN,minN,NatState.put,Outside] <;> omega

private theorem right_exec {R q : ℕ} {s : NatState} (hr : 1<R)
    (a : s.mem 51<R) (b : s.mem 50<R) (c : s.mem 47<R) (d : s.mem 48<R) (e : s.mem 49<R)
    (f : s.mem 53<R) (g : s.mem 54<R) :
    ∃ t, BEval R saveRight s 4 t ∧ Frame q s t ∧
      t.mem 51=s.mem 51 ∧ t.mem 52=s.mem 52 ∧
      t.mem 55=min (s.mem 50-s.mem 54-s.mem 51) (s.mem 48) ∧
      t.mem 56=min 1 (t.mem 55)*s.mem 47 ∧ t.mem 57=min (s.mem 53) (s.mem 49) ∧ t.mem 58=s.mem 49 := by
  unfold saveRight
  simp only [assigns]
  refine ⟨_,Executes.seq (m:=1) (n:=3) (.set ?_) (.seq (m:=1) (n:=2) (.set ?_)
    (.seq (m:=1) (n:=1) (.set ?_) (.seq (.set ?_) (.skip _)))),?_,?_⟩
  case refine_5 =>
    repeat' first | exact Frame.put _ (by simp [scratch])
                  | refine Frame.trans ?_ (Frame.put _ (by simp [scratch]))
  all_goals simp [trimName,emin,subE,mulE,Expr.small,Expr.eval,Op.nat,subN,mulN,minN,NatState.put,Outside] <;> omega


private theorem takeInitial_prefix (x : ParseSymbol) (xs : List ParseSymbol) (n : ℕ) :
    (takeInitial x (xs.take n)).1 = min n (takeInitial x xs).1 := by
  induction xs generalizing n with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    cases n with
    | zero => simp [takeInitial]
    | succ n =>
      by_cases e : x=y
      · subst y; simp [takeInitial, ih] <;> omega
      · simp [takeInitial,e]

private def trim (n : ℕ) (a : ℕ × ℕ) :=
  (min 1 (min n a.2)*a.1,min n a.2)

private theorem prefix_trim (name : ParseSymbol → ℕ) (op : FragmentPass) (rev : Bool)
    (xs : List ParseSymbol) (n : ℕ) :
    nameWord name (clipFragmentEnd op rev (xs.take n)).1 =
      trim n (nameWord name (clipFragmentEnd op rev xs).1) := by
  cases n with
  | zero => simp [clipFragmentEnd,nameWord,trim]
  | succ n =>
    cases xs with
    | nil => simp [clipFragmentEnd,nameWord,trim]
    | cons x xs =>
      cases op with
      | runs =>
        simp [clipFragmentEnd,nameWord,trim,takeInitial_prefix,
          show min 1 (min (n+1) ((takeInitial x xs).1+1)) = 1 by omega] <;> omega
      | half L =>
        cases rev <;> by_cases e : x∈L <;> simp [clipFragmentEnd,e,nameWord,trim]

private theorem initial (x : ParseSymbol) (xs : List ParseSymbol) :
    List.replicate (takeInitial x xs).1 x ++ (takeInitial x xs).2 = xs := by
  induction xs with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases e : x=y
    · subst y; simp [takeInitial,List.replicate_succ,ih]
    · simp [takeInitial,e]

private theorem end_cut (op : FragmentPass) (rev : Bool) (xs : List ParseSymbol) :
    rowTokens (clipFragmentEnd op rev xs).1 ++ (clipFragmentEnd op rev xs).2 = xs := by
  cases xs with
  | nil => simp [clipFragmentEnd,rowTokens]
  | cons x xs =>
    cases op with
    | runs => simp [clipFragmentEnd,rowTokens,List.replicate_succ,initial]
    | half L => cases rev <;> by_cases e : x ∈ L <;> simp [clipFragmentEnd,rowTokens,e]

private theorem arity (name : ParseSymbol → ℕ) (row : Option FragmentRow) :
    (nameWord name row).2 = (rowTokens row).length := by
  cases row <;> simp [rowTokens,nameWord]

private theorem right_trim (name : ParseSymbol → ℕ) (op : FragmentPass) (xs : List ParseSymbol)
    (l r : ℕ) (lo : l≤r) (hi : r≤xs.length) :
    let raw := layerSlice xs l r
    let a := (nameWord name (fragmentCut op raw).left).2
    nameWord name (fragmentCut op raw).right =
      trim (r-l-a) (nameWord name (descriptor true op xs r)) := by
  let raw := layerSlice xs l r
  let z := clipFragmentEnd op false raw
  have rev : z.2.reverse = (xs.take r).reverse.take (r-l-(nameWord name z.1).2) := by
    rw [arity,List.take_reverse,List.length_take,Nat.min_eq_left hi]
    apply congrArg List.reverse
    have len : raw.length=r-l := by simp [raw,layerSlice]; omega
    have eq : rowTokens z.1 ++ z.2 = raw := end_cut op false raw
    have bound := congrArg List.length eq
    rw [List.length_append,len] at bound
    rw [show r-(r-l-(rowTokens z.1).length)=l+(rowTokens z.1).length by omega,←List.drop_drop]
    have rawEq : (xs.take r).drop l = raw := by
      unfold raw layerSlice
      rw [List.take_drop, Nat.add_sub_of_le lo]
    rw [rawEq,←eq,List.drop_left]
  change nameWord name (clipFragmentEnd op true z.2.reverse).1 = _
  rw [rev,prefix_trim]
  rfl

private theorem apply_len (op : FragmentPass) (xs : List ParseSymbol) :
    (op.apply xs).length ≤ xs.length := by
  cases op with
  | runs =>
    simp only [FragmentPass.apply,runLevel,List.length_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [parseRuns]
      cases e : parseRuns xs with
      | nil => simp
      | cons z zs =>
        rw [e] at ih
        rcases z with ⟨y,n⟩
        by_cases he : x=y <;> simp [he] at * <;> omega
  | half L =>
    simp only [FragmentPass.apply]
    induction xs using halfLevel.induct L with
    | case1 => rfl
    | case2 => exact le_rfl
    | case3 x y xs h ih => rw [halfLevel,if_pos h]; simp; omega
    | case4 x y xs h ih => rw [halfLevel,if_neg h]; simpa using ih

private theorem descriptor_bounds {R : ℕ} (hR : 0<R) (op : FragmentPass)
    (rev : Bool) {name : ParseSymbol → ℕ} (xs : List ParseSymbol)
    (len : xs.length<R) (n : ∀ u∈xs,name u+1<R) :
    (nameWord name (clipFragmentEnd op rev xs).1).1<R ∧
    (nameWord name (clipFragmentEnd op rev xs).1).2<R := by
  constructor
  · cases xs with
    | nil => exact hR
    | cons x xs =>
      have ok := n x (by simp)
      cases op with
      | runs => exact ok
      | half L => cases rev <;> by_cases e : x∈L <;> simp [clipFragmentEnd,e,nameWord,hR,ok]
  · rw [arity]
    have := congrArg List.length (end_cut op rev xs)
    rw [List.length_append] at this
    omega

private theorem frontier_fit {R C q p : ℕ} {s : NatState} {op decode name tree}
    (h : Frontier R C q op decode name s.mem p tree) (hr : 0<R) :
    (words decode tree).length<R ∧ ∀u ∈ words decode tree, name u+1<R := by
  cases tree with
  | none => exact ⟨hr,by simp [words]⟩
  | some _ => exact ⟨h.2.count,h.2.names⟩

theorem solution (endpoints : NativeEndpointSpec)
    (alignment : ∀ (op : FragmentPass) (xs : List ParseSymbol) (l r : ℕ), l ≤ r → r ≤ xs.length →
      let x := lookupLeftCut op xs l
      let y := lookupRightCut op xs r
      y ≤ (op.apply xs).length ∧
        layerSlice (op.apply xs) (min x y) y = retainedFragment op (layerSlice xs l r)) :
    Specification := by
  constructor
  · intro op R C q p l r decode name tree s xs raw split x y hq hr lo hi plane temp root left right pop front
    obtain ⟨len,ns⟩ := frontier_fit front (by omega)
    change xs.length<R at len
    obtain ⟨h47,h48⟩ := descriptor_bounds (show 0<R by omega) op false (name:=name) (xs.drop l)
      (by rw [List.length_drop]; omega) (fun _ hx => ns _ (List.mem_of_mem_drop hx))
    obtain ⟨i,a,ci,ei,v47,v48,v49,inp,out,keep⟩ :=
      endpoints.1 op false R C q p l decode name tree s hq hr (le_trans lo hi) plane temp root left pop front
    obtain ⟨fa,ga⟩ := endpoint_frame hq inp out keep
    have a45 := (ga 45 (by omega)).trans left
    have a50 := (fa.fixed hq 50 (by omega)).trans right
    change a.mem 49=x at v49
    have fx : x<R := by
      apply lt_of_le_of_lt (apply_len op _)
      rw [List.length_take]; omega
    obtain ⟨b,eb,fb,b51,b52,b53,b54,b45⟩ := left_exec (q:=q) (show 1<R by omega)
      (a45.symm ▸ (show l<R by omega)) (a50.symm ▸ (show r<R by omega))
      (by rw [v47];exact h47) (by rw [v48];exact h48) (v49.symm ▸ fx)
    have sb := fa.trans fb
    obtain ⟨j,c,cj,ej,w47,w48,w49,inp',out',keep'⟩ :=
      endpoints.1 op true R C q p r decode name tree b hq hr hi
        ((sb.fixed hq 36 (by omega)).trans plane) ((sb.fixed hq 37 (by omega)).trans temp)
        ((sb.fixed hq 44 (by omega)).trans root) (b45.trans a50)
        ((sb.fixed hq 46 (by omega)).trans pop) (sb.front front)
    have align := alignment op xs l r lo hi
    have fy := lt_of_le_of_lt align.1 (lt_of_le_of_lt (apply_len op xs) len)
    change c.mem 49=y at w49
    change y<R at fy
    obtain ⟨fc,gc⟩ := endpoint_frame hq inp' out' keep'
    have c50 := ((sb.trans fc).fixed hq 50 (by omega)).trans right
    have c51 := (gc 51 (by omega)).trans b51
    have c52 := (gc 52 (by omega)).trans b52
    have c53 := ((gc 53 (by omega)).trans b53).trans v49
    have c54 := ((gc 54 (by omega)).trans b54).trans a45
    obtain ⟨g47,g48⟩ := descriptor_bounds (show 0<R by omega) op true (name:=name) (xs.take r).reverse
      (by rw [List.length_reverse,List.length_take];omega)
      (fun _ hx => ns _ (List.mem_of_mem_take (List.mem_reverse.mp hx)))
    obtain ⟨z,ez,fz,z51,z52,z55,z56,z57,z58⟩ := right_exec (q:=q) (show 1<R by omega)
      (by rw [c51,a50,a45];omega) (c50.symm ▸ (show r<R by omega))
      (by rw [w47];exact g47) (by rw [w48];exact g48) (w49.symm ▸ fy) (c53.symm ▸ fx) (c54.symm ▸ (show l<R by omega))
    have first : (z.mem 52,z.mem 51)=nameWord name split.left := by
      rw [z52,z51,c52,c51,b51,a50,a45,v47,v48]
      exact (prefix_trim name op false (xs.drop l) (r-l)).symm
    have second : (z.mem 56,z.mem 55)=nameWord name split.right := by
      have eq := congrArg Prod.snd first
      change z.mem 51=(nameWord name split.left).2 at eq
      rw [z51] at eq
      rw [z56,z55,c50,c54,eq,w47,w48]
      exact (right_trim name op xs l r lo hi).symm
    rw [c53,w49] at z57
    rw [w49] at z58
    refine ⟨i+(5+(j+4)),z,by omega,Executes.seq ei (.seq eb (.seq ej ez)),first,second,z57,z58,?_,?_,?_,sb.trans (fc.trans fz)⟩
    · rw [z57,z58];exact Nat.min_le_right _ _
    · rw [z58];exact align.1
    · rw [z57,z58];exact align.2
  · intro mode
    refine ⟨endpoints.2 _ _,?_,endpoints.2 _ _,?_⟩
    all_goals simp only [saveLeft,saveRight,assigns,Cmd.room] <;> decide
