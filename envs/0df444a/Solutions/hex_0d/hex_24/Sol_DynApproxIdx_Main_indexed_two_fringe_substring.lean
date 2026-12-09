-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_two_fringe_substring
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:45.738268+00:00
-- url     : https://prove2.me/submissions/a8cff803-b044-4cec-b3cb-396ed6dbca62

import Definitions.hex_1a.hex_dd.Def_DynApproxIdx_Main_SubstringFringeView
import Theorems.hex_ac.hex_a1.Thm_DynApproxIdx_Main_indexed_fragment_level
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
open DynApproxIdx.Main DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.SubstringFringeView
private abbrev W := List ParseSymbol
private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem stable_rows (p s : W) (h : boundary (· ≠ ·) p s) :
    parseRuns (p++s)=parseRuns p ++ parseRuns s := by
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases s with
      | nil => rfl
      | cons y ys =>
        obtain ⟨n,r,eq⟩ := rows_cons y ys
        have hn : x≠y := h x (by simp) y (by simp)
        change parseRuns (x::y::ys) = (x,1)::parseRuns (y::ys)
        rw [elem_rows x _ eq,if_neg hn,eq]
    | cons y ys =>
      have recEq := ih (shortened h)
      obtain ⟨n,r,eq⟩ := rows_cons y ys
      rw [eq] at recEq
      rw [List.cons_append,elem_rows x _ recEq,elem_rows x _ eq]
      by_cases hn : x=y <;> simp [hn]

private theorem stable_run (p s : W) (h : boundary (· ≠ ·) p s) :
    runLevel (p++s)=runLevel p ++ runLevel s := by simp [runLevel,stable_rows p s h]

private def halfSafe (left : Finset ParseSymbol) (x y : ParseSymbol) : Prop :=
  ¬ (x∈left ∧ y∉left)

private theorem stable_half (L : Finset ParseSymbol) (a b : W)
    (h : boundary (halfSafe L) a b) :
    halfLevel L (a++b) = halfLevel L a ++ halfLevel L b := by
  induction a using halfLevel.induct L with
  | case1 => simp [halfLevel]
  | case2 x =>
    cases b with
    | nil => simp [halfLevel]
    | cons y ys =>
      have miss := h x (by simp) y (by simp)
      change ¬ (x ∈ L ∧ y ∉ L) at miss
      change halfLevel L (x::y::ys) = x::halfLevel L (y::ys)
      rw [halfLevel,if_neg miss]
  | case3 x y xs hit ih =>
    have rr := ih (shortened (shortened h))
    rw [List.cons_append,List.cons_append,halfLevel,if_pos hit]
    conv_rhs => rw [halfLevel,if_pos hit,List.cons_append]
    rw [rr]
  | case4 x y xs miss ih =>
    have rr := ih (shortened h)
    rw [List.cons_append,List.cons_append,halfLevel,if_neg miss]
    conv_rhs => rw [halfLevel,if_neg miss,List.cons_append]
    rw [←List.cons_append,rr]


private def passEdge : FragmentPass → ParseSymbol → ParseSymbol → Prop
  | .runs => (· ≠ ·)
  | .half L => halfSafe L

private theorem stable_pass (f : FragmentPass) (a b : W)
    (h : boundary (passEdge f) a b) : f.apply (a++b)=f.apply a++f.apply b := by
  cases f with
  | runs => exact stable_run _ _ h
  | half L => exact stable_half _ _ _ h

private theorem initial_spec (x : ParseSymbol) (s : W) :
    s=List.replicate (takeInitial x s).1 x ++ (takeInitial x s).2 ∧
    ∀ y∈(takeInitial x s).2.head?, x≠y := by
  induction s with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · subst y
      simp only [takeInitial,if_true,List.replicate_succ,List.cons_append]
      exact ⟨congrArg (x::·) ih.1,ih.2⟩
    · simp [takeInitial,h]

private def directed (op : FragmentPass) (rev : Bool) (x y : ParseSymbol) : Prop :=
  if rev then passEdge op y x else passEdge op x y

private theorem clip_spec (op : FragmentPass) (rev : Bool) (s : W) :
    let z := clipFragmentEnd op rev s
    s=rowTokens z.1++z.2 ∧ (∀ r∈z.1,0 < r.2) ∧
    ∀ env : W, boundary (directed op rev) (env++rowTokens z.1) z.2 := by
  cases s with
  | nil => simp [clipFragmentEnd,rowTokens,boundary]
  | cons x xs =>
    cases op with
    | runs =>
      obtain ⟨eq,marks⟩ := initial_spec x xs
      simp only [clipFragmentEnd,rowTokens,Option.mem_some_iff,List.replicate_succ,List.cons_append]
      refine ⟨congrArg (x::·) eq,fun _ e => e ▸ Nat.zero_lt_succ _,?_⟩
      intro env a ha b hb
      have ex : x=a := by
        change a∈(env++List.replicate ((takeInitial x xs).1+1) x).getLast? at ha
        simpa [List.getLast?_append,List.getLast?_replicate] using ha
      subst a
      cases rev with
      | false => exact marks b hb
      | true => exact (marks b hb).symm
    | half L =>
      cases rev <;> by_cases real : x∈L
      · simp only [clipFragmentEnd,real,not_true_eq_false,decide_false,Bool.false_eq_true,
          if_false,rowTokens,List.nil_append,Option.not_mem_none,forall_false,implies_true,
          true_and,List.append_nil]
        intro env a ha b hb h
        have eq : x=b := by simpa using hb
        exact h.2 (eq ▸ real)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=a := by simpa [List.getLast?_append] using ha
        exact real (eq.symm ▸ h.1)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=a := by simpa [List.getLast?_append] using ha
        exact h.2 (eq ▸ real)
      · simp [clipFragmentEnd,real,rowTokens]
        intro env a ha b hb h
        have eq : x=b := by simpa using hb
        exact real (eq.symm ▸ h.1)

private theorem row_rev (r : Option FragmentRow) : (rowTokens r).reverse=rowTokens r := by
  cases r with
  | none => rfl
  | some v => cases v; simp [rowTokens]

private theorem cut_spec (op : FragmentPass) (s : W) :
    let z := fragmentCut op s
    s=rowTokens z.left++z.middle++rowTokens z.right ∧
      (∀ r∈z.left, 0 < r.2) ∧ (∀ r∈z.right, 0 < r.2) ∧
      (∀ a b : W, z.middle≠[] →
        op.apply (a++s++b)=op.apply (a++rowTokens z.left)++op.apply z.middle++
          op.apply (rowTokens z.right++b)) := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have hl := clip_spec op false s
      have hr := clip_spec op true t.reverse
      simp only [el,er] at hl hr
      have teq : t=m.reverse++rowTokens r := by
        simpa only [List.reverse_reverse,List.reverse_append,row_rev] using congrArg List.reverse hr.1
      have seq : s=rowTokens l++m.reverse++rowTokens r := by rw [hl.1,teq,List.append_assoc]
      simp only [fragmentCut,el,er]
      refine ⟨seq,hl.2.1,hr.2.1,?_⟩
      intro a b keep
      have gl : boundary (passEdge op) (a++rowTokens l) (m.reverse++rowTokens r++b) := by
        have old := hl.2.2 a
        rw [teq] at old
        change boundary (passEdge op) _ _ at old
        cases em : m.reverse with
        | nil => exact False.elim (keep em)
        | cons h n => simpa [boundary,em] using old
      have gr : boundary (passEdge op) m.reverse (rowTokens r++b) := by
        have old := hr.2.2 b.reverse
        intro x hx y hy
        have hy' : y∈(b.reverse++rowTokens r).getLast? := by
          have re : (rowTokens r++b).reverse=b.reverse++rowTokens r := by simp [row_rev]
          rwa [←re,List.getLast?_reverse]
        exact old _ hy' _ (by simpa using hx)
      have e1 := stable_pass op (a++rowTokens l) (m.reverse++rowTokens r++b) gl
      have e2 := stable_pass op m.reverse (rowTokens r++b) gr
      rw [seq]
      simpa [List.append_assoc] using e1.trans (by simpa [List.append_assoc] using congrArg (op.apply (a++rowTokens l)++·) e2)

private theorem apply_empty (op : FragmentPass) (s : W) : op.apply s=[] ↔ s=[] := by
  cases op with
  | runs =>
    cases s with
    | nil => simp [FragmentPass.apply,runLevel,parseRuns]
    | cons x xs =>
      obtain ⟨n,r,en⟩ := rows_cons x xs
      simp [FragmentPass.apply,runLevel,en]
  | half L =>
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 x => simp [FragmentPass.apply,halfLevel]
    | case3 _ _ _ hit _ => simp [FragmentPass.apply,halfLevel,hit]
    | case4 _ _ _ miss _ => simp [FragmentPass.apply,halfLevel,miss]


private theorem initial_cap (x : ParseSymbol) (p q : W) :
    (takeInitial x p).1=min p.length (takeInitial x (p++q)).1 := by
  induction p with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases h : x=y
    · simp only [takeInitial,if_pos h,List.cons_append,List.length_cons]
      omega
    · simp [takeInitial,h]

private theorem hold_cap (op : FragmentPass) (rev : Bool) (p q : W) :
    fragmentHold op rev p=min p.length (fragmentHold op rev (p++q)) := by
  cases p with
  | nil => simp [fragmentHold,clipFragmentEnd,rowTokens]
  | cons x xs =>
    cases op with
    | runs =>
      have eq := initial_cap x xs q
      simp only [fragmentHold,List.cons_append,clipFragmentEnd,rowTokens,List.length_replicate,List.length_cons]
      omega
    | half L => cases rev <;> by_cases mem : x∈L <;>
        simp [fragmentHold,clipFragmentEnd,mem,rowTokens]

private theorem raw_cuts (op : FragmentPass) (a s b : W) :
    let z := fragmentCut op s
    let lo := a.length+fragmentHold op false (s++b)
    let hi := a.length+s.length-fragmentHold op true (a++s).reverse
    (z.middle=[] → hi≤lo) ∧ (z.middle ≠ [] →
       lo=(a++rowTokens z.left).length ∧ hi=(a++rowTokens z.left++z.middle).length) := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have lt := (clip_spec op false s).1
      simp only [el] at lt
      have rt := (clip_spec op true t.reverse).1
      simp only [er] at rt
      have al := hold_cap op false s b
      change (rowTokens (clipFragmentEnd op false s).1).length = _ at al
      rw [el] at al
      have ar := hold_cap op true t.reverse ((rowTokens l).reverse++a.reverse)
      change (rowTokens (clipFragmentEnd op true t.reverse).1).length = _ at ar
      rw [er] at ar
      have hrev : (a++s).reverse=t.reverse++((rowTokens l).reverse++a.reverse) := by
        rw [lt]; simp [List.reverse_append,List.append_assoc]
      rw [←hrev] at ar
      have tl := congrArg List.length lt
      have tr := congrArg List.length rt
      simp only [List.length_append,List.length_reverse] at ar tl tr
      simp only [fragmentCut,el,er,List.length_append,List.length_reverse]
      simp only [] at al ar
      constructor
      · intro emp
        have e0 := congrArg List.length emp
        simp only [List.length_reverse,List.length_nil] at e0
        omega
      · intro ne
        have pos : 0 < m.length := by simpa [List.length_pos_iff] using ne
        constructor <;> omega

private theorem join_run_len (a b : List ParseRunRow) :
    a.length ≤ (closeParseCursor (joinRunEnds a b)).length := by
  cases a with
  | nil => simp
  | cons x xs =>
    cases b with
    | nil => simp [closeParseCursor,joinRunEnds,prependRunRow]
    | cons y ys => by_cases same : x.1=y.1 <;>
        simp [closeParseCursor,joinRunEnds,prependRunRow,same]

private theorem join_half_len (L : Finset ParseSymbol) (x y : Option ParseSymbol) (a b : W) :
    a.length ≤ (closeParseCursor (joinHalfEnds L x y a b)).length := by
  cases a with
  | nil => simp
  | cons p ps =>
    cases b with
    | nil => simp [closeParseCursor,joinHalfEnds]
    | cons q qs =>
      cases x with
      | none => simp [closeParseCursor,joinHalfEnds]
      | some x =>
        cases y with
        | none => simp [closeParseCursor,joinHalfEnds]
        | some y => by_cases hit : x∈L ∧ y∉L <;>
            simp [closeParseCursor,joinHalfEnds,hit]

private theorem append_mono (op : FragmentPass) (p q : W) :
    (op.apply p).length≤(op.apply (p++q)).length := by
  cases op with
  | runs =>
    have h := join_run_len (parseRuns p).reverse (parseRuns q)
    simpa [FragmentPass.apply,runLevel,recompression_boundary_join.1] using h
  | half L =>
    have h := join_half_len L p.getLast? q.head? (halfLevel L p).reverse (halfLevel L q)
    simpa [FragmentPass.apply,recompression_boundary_join.2.1] using h

private theorem prefix_mono (op : FragmentPass) (w : W) {a b : ℕ} (h : a≤b) :
    (op.apply (w.take a)).length ≤ (op.apply (w.take b)).length := by
  have j := append_mono op ((w.take b).take a) ((w.take b).drop a)
  rw [List.take_append_drop] at j
  simpa [List.take_take,Nat.min_eq_left h] using j

private theorem stable_middle (op : FragmentPass) (a s : W) (keep : (fragmentCut op s).middle≠[]) :
    let z := fragmentCut op s
    op.apply ((a++rowTokens z.left)++z.middle)=op.apply (a++rowTokens z.left)++op.apply z.middle := by
  cases el : clipFragmentEnd op false s with
  | mk l t =>
    cases er : clipFragmentEnd op true t.reverse with
    | mk r m =>
      have old := (clip_spec op false s).2.2 a
      simp only [el] at old
      have hs := (clip_spec op true t.reverse).1
      simp only [er] at hs
      have teq : t=m.reverse++rowTokens r := by
        simpa [row_rev] using congrArg List.reverse hs
      rw [teq] at old
      simp only [fragmentCut,el,er] at keep ⊢
      apply stable_pass
      change boundary (passEdge op) (a++rowTokens l) (m.reverse++rowTokens r) at old
      cases e : m.reverse with
      | nil => exact False.elim (keep e)
      | cons x xs => simpa [e,boundary] using old

private theorem cut_interval (op : FragmentPass) (a s b : W) :
    let whole := a++s++b
    let x := lookupLeftCut op whole a.length
    let y := lookupRightCut op whole (a.length+s.length)
    retainedFragment op s=layerSlice (op.apply whole) x y ∧
      (x<y ↔ retainedFragment op s≠[]) ∧ y≤(op.apply whole).length := by
  let w := a++s++b
  let lo := a.length+fragmentHold op false (s++b)
  let hi := a.length+s.length-fragmentHold op true (a++s).reverse
  let z := fragmentCut op s
  have lb : lookupLeftCut op w a.length=(op.apply (w.take lo)).length := by
    simp [lookupLeftCut,w,lo,List.append_assoc]
  have ub : lookupRightCut op w (a.length+s.length)=(op.apply (w.take hi)).length := by
    have E : w.take (a.length+s.length)=a++s := by
      rw [←List.length_append]; exact List.take_left
    simp only [lookupRightCut,hi,E]
  change _=layerSlice (op.apply w) _ _ ∧ _
  rw [lb,ub]
  have top := append_mono op (w.take hi) (w.drop hi)
  rw [List.take_append_drop] at top
  refine ⟨?_,?_,top⟩
  all_goals
    by_cases gone : z.middle=[]
    · have hraw := (raw_cuts op a s b).1 gone
      have le : (op.apply (w.take hi)).length ≤ (op.apply (w.take lo)).length := prefix_mono op w hraw
      have nil : retainedFragment op s=[] := (apply_empty op _).mpr gone
      first | solve | simp [nil,layerSlice,Nat.sub_eq_zero_of_le le] | simp [nil, Nat.not_lt_of_ge le]
    · obtain ⟨L,R⟩ := (raw_cuts op a s b).2 gone
      change lo=(a++rowTokens z.left).length at L
      change hi=(a++rowTokens z.left++z.middle).length at R
      let A := a++rowTokens z.left
      let C := rowTokens z.right++b
      have form : w=A++z.middle++C := by
        have h := (cut_spec op s).1
        change s=rowTokens z.left++z.middle++rowTokens z.right at h
        simp only [w,A,C,h,List.append_assoc]
      have rawL : w.take lo=A := by
        rw [L,form,List.append_assoc]; exact List.take_left
      have rawR : w.take hi=A++z.middle := by
        rw [R,form]; exact List.take_left
      have pref : op.apply (A++z.middle)=op.apply A++op.apply z.middle := stable_middle _ _ _ gone
      have split : op.apply w=op.apply A++op.apply z.middle++op.apply C := (cut_spec op s).2.2.2 a b gone
      have pos : 0 < (op.apply z.middle).length :=
        List.length_pos_iff.mpr (fun n => gone ((apply_empty op _).mp n))
      rw [rawL,rawR,pref,List.length_append]
      first
        | rw [split,List.append_assoc]; simp [retainedFragment,layerSlice,z]
        | exact ⟨fun _ n => gone ((apply_empty op _).mp n),fun _ => by omega⟩
private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem half_len (L : Finset ParseSymbol) (s : W) :
    (halfLevel L s).length ≤ s.length := by
  induction s using halfLevel.induct L with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y xs hit ih =>
    rw [halfLevel,if_pos hit]
    simp only [List.length_cons]
    omega
  | case4 x y xs miss ih =>
    rw [halfLevel,if_neg miss]
    simp only [List.length_cons] at *
    omega


private theorem pass_shrinks (op : FragmentPass) (s : W) : (op.apply s).length ≤ s.length := by
  cases op with
  | runs => exact run_len _
  | half L => exact half_len _ _

private theorem at_interval (op : FragmentPass) (w : W) (l r : ℕ) (hl : l≤r) (hr : r≤w.length) :
    let x := lookupLeftCut op w l
    let y := lookupRightCut op w r
    retainedFragment op (layerSlice w l r)=layerSlice (op.apply w) x y ∧
      (x<y ↔ retainedFragment op (layerSlice w l r)≠[]) ∧ y≤(op.apply w).length := by
  let a := w.take l
  let s := layerSlice w l r
  let b := w.drop r
  have la : a.length=l := by simp [a,Nat.min_eq_left (hl.trans hr)]
  have ls : s.length=r-l := by simp [s,layerSlice,Nat.min_eq_left (Nat.sub_le_sub_right hr l)]
  have ls' : a.length + s.length=r := by omega
  have form : a++s++b=w := by
    change w.take l++(w.drop l).take (r-l)++w.drop r=w
    rw [←List.take_add,Nat.add_sub_of_le hl,List.take_append_drop]
  have h := cut_interval op a s b
  have e : l+s.length=r := by omega
  simpa only [form,la,e] using h


private theorem cap_row (op : FragmentPass) (rev : Bool) (p q : W) :
    trim p.length (clipFragmentEnd op rev (p++q)).1=(clipFragmentEnd op rev p).1 := by
  cases p with
  | nil => cases h : (clipFragmentEnd op rev q).1 <;> simp [clipFragmentEnd,trim]
  | cons x xs =>
    cases op with
    | runs =>
      have cap := initial_cap x xs q
      simp only [List.cons_append,List.length_cons,clipFragmentEnd,trim]
      have m : min (xs.length+1) ((takeInitial x (xs++q)).1+1)=(takeInitial x xs).1+1 := by omega
      dsimp only [bind,Option.bind];rw [m];rfl
    | half L =>
      cases rev <;> by_cases h : x∈L <;> simp [clipFragmentEnd,trim,h]

private theorem left_right (op : FragmentPass) (a s b : W) :
    let l := trim s.length (clipFragmentEnd op false (s++b)).1
    let r := trim (s.length-arity l) (clipFragmentEnd op true (a++s).reverse).1
    l=(fragmentCut op s).left ∧ r=(fragmentCut op s).right := by
  rw [cap_row]
  cases eq : clipFragmentEnd op false s with
  | mk l t =>
    have sp := (clip_spec op false s).1
    rw [eq] at sp
    have cnt : (rowTokens l).length=arity l := by cases l <;> simp [rowTokens,arity]
    have lens := congrArg List.length sp
    simp only [List.length_append,cnt] at lens
    have rev : (a++s).reverse=t.reverse++((rowTokens l).reverse++a.reverse) := by
      conv_lhs => rw [sp];simp [List.reverse_append,List.append_assoc]
    simp only [fragmentCut,eq]
    constructor
    · trivial
    · rw [rev,show s.length-arity l=t.reverse.length by simp;omega,cap_row]


private theorem run_subadd (p s : W) : (runLevel (p++s)).length ≤ (runLevel p).length+(runLevel s).length := by
  simp only [runLevel,List.length_map]
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.singleton_append,rows_length]
      split <;> simp [parseRuns]
    | cons y ys =>
      rw [List.cons_append,rows_length,rows_length x (y::ys)]
      change _ + (if (y::(ys++s)).head?=some x then 0 else 1) ≤ _
      simp only [List.head?_cons]
      by_cases h : some y = some x <;> simp [h] at * <;> omega

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

private def mass (op : FragmentPass) (s : W) :=
  match op with
  | .runs => (runLevel s).length
  | .half _ => s.length

private theorem mass_bounds (op : FragmentPass) (s : W) :
    (op.apply s).length ≤ mass op s ∧ mass op s ≤ s.length := by
  cases op with
  | runs => exact ⟨le_rfl,run_len s⟩
  | half side => exact ⟨half_len side s,le_rfl⟩
private theorem mass_add (op : FragmentPass) (p s : W) :
    mass op (p++s) ≤ mass op p+mass op s := by
  cases op with
  | runs => exact run_subadd p s
  | half _ => simp [mass]
private theorem mass_row (r : Option FragmentRow) : mass .runs (rowTokens r) ≤ 1 := by
  cases r with
  | none => simp [rowTokens,mass,runLevel,parseRuns]
  | some v =>
    obtain ⟨x,n⟩ := v
    cases n with
    | zero => simp [rowTokens,mass,runLevel,parseRuns]
    | succ n => simp [rowTokens,mass,runLevel,rep_rows]
private theorem cap_side (op : FragmentPass) (rev : Bool) (s : W) :
    mass op (rowTokens (clipFragmentEnd op rev s).1) ≤ 1 := by
  cases op with
  | runs => exact mass_row _
  | half side =>
    cases s with
    | nil => simp [clipFragmentEnd,mass,rowTokens]
    | cons x xs =>
      cases rev <;> by_cases mem : x∈side <;> simp [clipFragmentEnd,mass,rowTokens,mem]
private theorem cut_cap (op : FragmentPass) (s : W) :
    mass op (rowTokens (fragmentCut op s).left) ≤ 1 ∧ mass op (rowTokens (fragmentCut op s).right) ≤ 1 :=
  ⟨cap_side op false s,cap_side op true _⟩


private theorem encoded_row (L : Option FragmentRow) : compactRow L=parseRuns (rowTokens L) := by
  cases L with
  | none => rfl
  | some v =>
    obtain ⟨x,n⟩ := v
    cases n with
    | zero => rfl
    | succ n => simp [compactRow,rowTokens,rep_rows]

private theorem half_row (L : Option FragmentRow) (cap : (rowTokens L).length≤1) :
    (compactRow L).map Prod.fst=rowTokens L := by
  cases L with
  | none => rfl
  | some v =>
    obtain ⟨x,n⟩ := v
    have le : n≤1 := by simpa [rowTokens] using cap
    interval_cases n <;> rfl

private theorem compact_correct (op : FragmentPass) (a b : W) (L R : Option FragmentRow)
    (l : mass op (rowTokens L)≤1) (r : mass op (rowTokens R)≤1) :
    compress op a L R b=op.apply (a++rowTokens L++rowTokens R++b) := by
  cases op with
  | runs =>
    simp only [compress,encoded_row,mergeRows,recompression_boundary_join.1,FragmentPass.apply,runLevel]
  | half side => simp only [compress,half_row L l,half_row R r,FragmentPass.apply]
    
private theorem stable_step (op : FragmentPass) (w : W) (v : View) (ordered : v.first≤v.stop)
    (endok : v.stop≤w.length) (getL getR : ReadEnd)
    (leftRead : getL v.first = ((clipFragmentEnd op false (w.drop v.first)).1,lookupLeftCut op w v.first))
    (rightRead : getR v.stop = ((clipFragmentEnd op true (w.take v.stop).reverse).1,lookupRightCut op w v.stop)) :
    let out:=advance op getL getR v
    out.tokens (op.apply w)=op.apply (v.tokens w) ∧ out.first≤out.stop ∧
    out.stop≤(op.apply w).length ∧ out.fringe≤v.fringe+2 := by
  let s:=layerSlice w v.first v.stop
  let a:=w.take v.first
  let b:=w.drop v.stop
  have la : a.length=v.first := by simp [a,Nat.min_eq_left (ordered.trans endok)]
  have ls : s.length=v.stop-v.first := by simp [s,layerSlice,Nat.min_eq_left (Nat.sub_le_sub_right endok v.first)]
  have form : a++s++b=w := by
    change w.take v.first++(w.drop v.first).take (v.stop-v.first)++w.drop v.stop=w
    rw [←List.take_add,Nat.add_sub_of_le ordered,List.take_append_drop]
  have suf : w.drop v.first=s++b := by conv_lhs => rw [←form,←la];simp
  have pref : w.take v.stop=a++s := by
    have n : (a++s).length=v.stop := by simp [la,ls];omega
    rw [←form,←n,List.take_left]
  let z:=fragmentCut op s
  let x:=lookupLeftCut op w v.first
  let y:=lookupRightCut op w v.stop
  obtain ⟨retain,live,endbound⟩ := at_interval op w v.first v.stop ordered endok
  change op.apply z.middle=layerSlice (op.apply w) x y at retain
  change x<y ↔ op.apply z.middle≠[] at live
  have arms:=left_right op a s b
  have L : trim (v.stop-v.first) (clipFragmentEnd op false (w.drop v.first)).1=z.left := by rw [suf,←ls];exact arms.1
  have R : trim (v.stop-v.first-arity z.left) (clipFragmentEnd op true (w.take v.stop).reverse).1=z.right := by
    rw [pref,←ls,←arms.1];exact arms.2
  obtain ⟨lc,rc⟩ := cut_cap op s
  change mass op (rowTokens z.left)≤1 at lc
  change mass op (rowTokens z.right)≤1 at rc
  have nc : mass op (rowTokens none)≤1 := by cases op <;> simp [mass,rowTokens,runLevel,parseRuns]
  obtain ⟨decomp,_,_,protect⟩ := cut_spec op s
  change s=rowTokens z.left++z.middle++rowTokens z.right at decomp
  dsimp only [advance]
  rw [leftRead,rightRead]
  simp only [L,R]
  change (let out:=if x<y then View.mk (compress op v.left z.left none []) x y (compress op [] none z.right v.right)
                else View.mk (compress op v.left z.left z.right v.right) 0 0 []
          out.tokens (op.apply w)=op.apply (v.tokens w) ∧ out.first≤out.stop ∧
          out.stop≤(op.apply w).length ∧ out.fringe≤v.fringe+2)
  by_cases same : x<y
  · rw [if_pos same]
    have active : z.middle≠[] := by intro nil;apply live.mp same;exact (apply_empty op _).2 nil
    have sl:=compact_correct op v.left [] z.left none lc nc
    have sr:=compact_correct op [] v.right none z.right nc rc
    simp only [show rowTokens none=[] from rfl,List.append_nil,List.nil_append] at sl sr
    refine ⟨?_,same.le,endbound,?_⟩
    · change _++layerSlice (op.apply w) x y++_=_
      rw [sl,sr,←retain]
      exact (protect v.left v.right active).symm
    · change (compress _ _ _ _ _).length+(compress _ _ _ _ _).length≤v.left.length+v.right.length+2
      rw [sl,sr]
      have a0 := (mass_bounds op v.left).2
      have b0 := (mass_bounds op v.right).2
      have A := mass_add op v.left (rowTokens z.left)
      have B := mass_add op (rowTokens z.right) v.right
      have C := (mass_bounds op (v.left++rowTokens z.left)).1
      have D := (mass_bounds op (rowTokens z.right++v.right)).1
      omega
  · rw [if_neg same]
    have exhausted : z.middle=[] := (apply_empty op _).1 (by by_contra pn; exact same (live.mpr pn))
    have full := compact_correct op v.left v.right z.left z.right lc rc
    rw [exhausted,List.append_nil] at decomp
    refine ⟨?_,by simp,by simp,?_⟩
    · simp only [View.tokens,layerSlice,List.drop_zero,Nat.sub_self,List.take_zero,List.append_nil]
      change _=op.apply (v.left++s++v.right)
      rw [decomp,full,List.append_assoc v.left]
    · change (compress _ _ _ _ _).length+0≤v.left.length+v.right.length+2
      rw [full]
      have a0 := (mass_bounds op v.left).2
      have b0 := (mass_bounds op v.right).2
      have A := mass_add op v.left (rowTokens z.left)
      have B := mass_add op (v.left++rowTokens z.left) (rowTokens z.right)
      have C := mass_add op (v.left++rowTokens z.left++rowTokens z.right) v.right
      have D := (mass_bounds op (v.left++rowTokens z.left++rowTokens z.right++v.right)).1
      omega

private theorem array_step (op : FragmentPass) (w : W) (v : View) (order : v.first≤v.stop)
    (bound : v.stop≤w.length) :
    let row:=makeRow op w
    let out:=advance op (arrayLeft row) (arrayRight row) v
    out.tokens (op.apply w)=op.apply (v.tokens w) ∧ out.first≤out.stop ∧
    out.stop≤(op.apply w).length ∧ out.fringe≤v.fringe+2 := by
  apply stable_step op w v order bound
  · have valid : v.first<w.length+1 := by omega
    simp [arrayLeft,makeRow,makeFragmentOracleRow,valid]
  · have valid : v.stop<w.length+1 := by omega
    simp [arrayRight,makeRow,makeFragmentOracleRow,valid]

private theorem walk_spec (ops : List FragmentPass) (w : W) (v : View) (order : v.first≤v.stop)
    (bound : v.stop≤w.length) :
    let data:=walk v ops (build w ops).rows
    let top:=topLayer w ops
    data.1.tokens top=topLayer (v.tokens w) ops ∧ data.1.first≤data.1.stop ∧
    data.1.stop≤top.length ∧ data.1.fringe≤v.fringe+2*ops.length ∧
    data.2≤ops.length*(v.fringe+ops.length+3) := by
  induction ops generalizing w v with
  | nil => simp [topLayer,walk,order,bound]
  | cons op ops ih =>
    let step:=advance op (arrayLeft (makeRow op w)) (arrayRight (makeRow op w)) v
    obtain ⟨stepok,lr,rb,flat⟩ := array_step op w v order bound
    change step.tokens (op.apply w)=op.apply (v.tokens w) at stepok
    change step.fringe≤v.fringe+2 at flat
    obtain ⟨made,co,cb,cf,cost⟩ := ih (op.apply w) step lr rb
    simp only [build,walk,topLayer,List.length_cons]
    refine ⟨by simpa only [stepok] using made,co,cb,?_,?_⟩
    · change (walk step ops (build (op.apply w) ops).rows).1.fringe≤v.fringe+2*(ops.length+1)
      omega
    · have h:=Nat.mul_le_mul_left ops.length flat
      change v.fringe+4+(walk step ops (build (op.apply w) ops).rows).2≤(ops.length+1)*(v.fringe+(ops.length+1)+3)
      nlinarith only [cost,h]

private theorem view_rows (v : View) (global : W) :
    (asRows v).rows (parseRuns global)=(v.tokens (runLevel global)).map decode := by
  have inv : (runLevel global).map decode=parseRuns global := by
    simp [runLevel,List.map_map,Function.comp_def,decode]
  simp only [View.tokens,layerSlice,asRows,RowView.rows,List.map_append,List.map_take,List.map_drop,inv]

theorem solution (w : List ParseSymbol) (ops : List FragmentPass) (l r : ℕ) (order : l≤r) (bound : r≤w.length) :
    let top:=topLayer w ops
    let part:=topLayer (layerSlice w l r) ops
    let data:=sliceView w ops l r
    let table:=rowView (makeRow .runs top) data.1
    data.1.tokens top=part ∧ data.1.first≤data.1.stop ∧ data.1.stop≤top.length ∧
    data.1.fringe≤2*ops.length ∧ data.2≤ops.length*(ops.length+3) ∧
    table.rows (parseRuns top)=parseRuns part ∧ table.first≤table.stop ∧
    table.stop≤(parseRuns top).length ∧ table.left.length+table.right.length≤2*(ops.length+1) := by
  intro top part data table
  obtain ⟨str,ord,last,sz,cost⟩ := walk_spec ops w (start l r) order bound
  change data.1.tokens top=topLayer ((start l r).tokens w) ops at str
  have init : (start l r).tokens w=layerSlice w l r := by simp [start,View.tokens]
  rw [init] at str
  change data.1.tokens top=part at str
  change data.1.fringe≤(start l r).fringe+2*ops.length at sz
  have cap : data.1.fringe≤2*ops.length := by simpa only [show (start l r).fringe=0 from rfl,Nat.zero_add] using sz
  change data.2≤ops.length*((start l r).fringe+ops.length+3) at cost
  have boundCost : data.2≤ops.length*(ops.length+3) := by simpa only [show (start l r).fringe=0 from rfl,Nat.zero_add] using cost
  let next:=advance .runs (arrayLeft (makeRow .runs top)) (arrayRight (makeRow .runs top)) data.1
  obtain ⟨out,a,b,c⟩ := array_step .runs top data.1 ord last
  change next.tokens (runLevel top)=runLevel (data.1.tokens top) at out
  change next.fringe≤data.1.fringe+2 at c
  rw [str] at out
  refine ⟨str,ord,last,cap,boundCost,?_,a,?_,?_⟩
  · change (asRows next).rows (parseRuns top)=_
    rw [view_rows,out];simp [runLevel,List.map_map,Function.comp_def,decode]
  · change next.stop≤(parseRuns top).length
    change next.stop≤(runLevel top).length at b
    simpa only [runLevel,List.length_map] using b
  · change (next.left.map decode).length+(next.right.map decode).length≤2*(ops.length+1)
    simp only [List.length_map];change next.fringe≤_;omega
