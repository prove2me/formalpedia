-- Prove2me | solution 1 for DynApproxIdx.Main.measured_recompression_edit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:22:51.791842+00:00
-- url     : https://prove2.me/submissions/6d211558-fea7-4dd3-8612-4acebd4661c5

import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice
import Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_b2.hex_2c.Thm_DynApproxIdx_Main_recompression_boundary_join
open DynApproxIdx.Main LocalParseSplice MeasuredParseEndpoints MeasuredSequence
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

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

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

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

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

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem joined (a b : W) :
    mergeRuns (parseRuns a) (parseRuns b)=parseRuns (a++b) := recompression_boundary_join.1 a b
private theorem edge_rows (r : Option FragmentRow) (pos : ∀ a∈r, 0<a.2) : parseRuns (rowTokens r)=r.toList := by
  cases r with
  | none => rfl
  | some a =>
    have h := pos a rfl
    cases a with
    | mk x n => cases n with
      | zero => contradiction
      | succ n => exact rep_rows x n
private theorem half_unit (side : Finset ParseSymbol) (rev : Bool) (x : W) :
    rowTokens (clipFragmentEnd (.half side) rev x).1=((clipFragmentEnd (.half side) rev x).1.toList.map Prod.fst) := by
  cases x with
  | nil => rfl
  | cons x xs =>
    cases rev <;> by_cases q : x∈side <;> simp [clipFragmentEnd,q,rowTokens]
private theorem contexts (op : FragmentPass) (a b : W) :
    let l := (clipFragmentEnd op true a.reverse).1
    let r := (clipFragmentEnd op false b).1
    let p := (clipFragmentEnd op true a.reverse).2.reverse
    let s := (clipFragmentEnd op false b).2
    a=p++rowTokens l ∧ b=rowTokens r++s ∧
    (∀ m : W, op.apply (a++m++b) = op.apply p++op.apply (rowTokens l++m++rowTokens r)++op.apply s) ∧
    (op.apply a).length=(op.apply p).length+l.toList.length := by
  intro l r p s
  have one := clip_spec op true a.reverse
  have two := clip_spec op false b
  have leftEq : a=p++rowTokens l := by simpa [p,l,row_rev] using congrArg List.reverse one.1
  have rightEq : b=rowTokens r++s := two.1
  have lb (x : W) : boundary (passEdge op) p (rowTokens l++x) := by
    intro u hu v hv
    have e := one.2.2 x.reverse
    have iv : v∈(x.reverse++rowTokens l).getLast? := by
      have q : x.reverse++rowTokens l=(rowTokens l++x).reverse := by simp [row_rev]
      simpa [q] using hv
    exact e _ iv _ (by simpa [p] using hu)
  have rb (x : W) : boundary (passEdge op) (x++rowTokens r) s := two.2.2 x
  have eql : op.apply a=op.apply p++op.apply (rowTokens l) := by
    calc op.apply a = op.apply (p++rowTokens l) := congrArg op.apply leftEq
         _ = _ := stable_pass _ _ _ (by simpa using lb [])
  have size : (op.apply (rowTokens l)).length=l.toList.length := by
    cases op with
    | runs =>
      change (runLevel _).length=_
      simp only [runLevel,List.length_map];exact congrArg List.length (edge_rows l one.2.1)
    | half side =>
      have u := half_unit side true a.reverse
      change rowTokens l=l.toList.map Prod.fst at u
      rw [u];cases l <;> rfl
  refine ⟨leftEq,rightEq,?_,by rw [eql,List.length_append,size]⟩
  intro m
  have e1 := stable_pass op p (rowTokens l++(m++rowTokens r++s)) (lb _)
  have e2 := stable_pass op (rowTokens l++m++rowTokens r) s (rb _)
  calc
    op.apply (a++m++b)=op.apply (p++(rowTokens l++(m++rowTokens r++s))) := by
      rw [leftEq,rightEq];simp only [List.append_assoc]
    _ = _ := by rw [e1];simpa only [List.append_assoc] using congrArg (op.apply p ++ ·) e2
private theorem emit_spec (op : FragmentPass) (a b m : W) :
    let l := (clipFragmentEnd op true a.reverse).1
    let r := (clipFragmentEnd op false b).1
    let v := emit op l r m
    v=op.apply (rowTokens l++m++rowTokens r) ∧ v.length ≤ m.length+2 := by
  intro l r v
  have lp := (clip_spec op true a.reverse).2.1
  have rp := (clip_spec op false b).2.1
  cases op with
  | runs =>
    have le : parseRuns (rowTokens l)=l.toList := edge_rows _ lp
    have re : parseRuns (rowTokens r)=r.toList := edge_rows _ rp
    have correct : v=runLevel (rowTokens l++m++rowTokens r) := by
      dsimp [v,emit];rw [←le,←re,joined,joined];rfl
    refine ⟨correct,?_⟩
    rw [correct]
    have lc := run_subadd (rowTokens l) m
    have rc := run_subadd (rowTokens l++m) (rowTokens r)
    have lens (d : Option FragmentRow) (pos : ∀ a∈d,0<a.2) : (runLevel (rowTokens d)).length ≤ 1 := by
      simp only [runLevel,List.length_map,edge_rows d pos];cases d <;> simp
    have := lens l lp;have := lens r rp;have := run_len m;omega
  | half side =>
    have le := half_unit side true a.reverse
    have re := half_unit side false b
    change rowTokens l=l.toList.map Prod.fst at le
    change rowTokens r=r.toList.map Prod.fst at re
    refine ⟨by rw [le,re];rfl,?_⟩
    have lim := half_len side (l.toList.map Prod.fst++m++r.toList.map Prod.fst)
    have lc : l.toList.length ≤ 1 := by cases l <;> simp
    have rc : r.toList.length ≤ 1 := by cases r <;> simp
    change (halfLevel side _).length ≤ _
    simp only [List.length_append,List.length_map] at lim;omega
private theorem lifted (op : FragmentPass) (p s old new : W) :
    let z := lift op (info op p) (info op s) old new
    applies z (op.apply (p++old++s)) (op.apply (p++new++s)) ∧ z.old.length ≤ old.length+2 ∧ z.new.length ≤ new.length+2 := by
  intro z
  have comp := (measured_parse_fragment_endpoints op none (by simp [Sound]) 0).2.2.2.2.2.2
  obtain ⟨_,_,eq,num⟩ := contexts op p s
  obtain ⟨before,bs⟩ := emit_spec op p s old
  obtain ⟨after,as⟩ := emit_spec op p s new
  dsimp only [z,lift];rw [(comp p).2,(comp s).1]
  refine ⟨⟨_,_,?_,(eq old).trans (by rw [before]),(eq new).trans (by rw [after])⟩,bs,as⟩
  change _=(op.apply p).length-_; omega
private abbrev info_base (f : FragmentPass) := measured_parse_fragment_endpoints f none (by simp [Sound]) 0
private abbrev sequence_spec (f : FragmentPass) := measured_sequence_splice ParseSymbol Info (ops f) (info f) (fun _ => rfl) (info_base f).2.2.1
private theorem new_tree (f : FragmentPass) (s : Tokens) : Sound (ops f) (fromList f s) ∧ flatten (fromList f s)=s := by
  induction s with
  | nil => exact ⟨by simp [Sound,fromList],rfl⟩
  | cons x s ih =>
    have tipok : Sound (ops f) (some (tip (ops f) x)) := by
      intro t ht;obtain rfl := Option.mem_some_iff.mp ht;exact Good.leaf _
    obtain ⟨ok,eq⟩ := (sequence_spec f).1 _ _ 0 0 ih.1 tipok
    exact ⟨ok,eq.trans (by rw [ih.2];simp [flatten,tip,Tree.contents])⟩
private theorem rank_divide (f : FragmentPass) (t : Seq ParseSymbol Info) (i : ℕ) (g : Sound (ops f) t) :
    Sound (ops f) (divide (ops f) t i).2 ∧ flatten (divide (ops f) t i).2=(flatten t).drop i := by
  cases t with
  | none => exact ⟨g,by simp [flatten,divide]⟩
  | some t =>
    obtain ⟨_,ok,_,eq,_⟩ := ((sequence_spec f).2 t.height t (g t rfl)).2.2.2.2.2 i
    exact ⟨ok,by simpa [divide,flatten] using eq⟩
private theorem step_spec (f : FragmentPass) (t : Seq ParseSymbol Info) (g : Sound (ops f) t)
    (x y : Tokens) (v : Patch) (xs : flatten t=x) (live : applies v x y) :
    let z := levelStep f t v
    Sound (ops f) z.1 ∧ flatten z.1=y ∧ applies z.2 (f.apply x) (f.apply y) ∧
    z.2.old.length ≤ v.old.length+2 ∧ z.2.new.length ≤ v.new.length+2 := by
  obtain ⟨a,b,base,before,after⟩ := live
  let l := divide (ops f) t v.start
  let r := divide (ops f) l.2 v.old.length
  have prefixText : (flatten t).take v.start=a := by rw [xs,before,←base,List.append_assoc,List.take_left]
  have restText : (flatten t).drop v.start=v.old++b := by rw [xs,before,←base,List.append_assoc,List.drop_left]
  obtain ⟨gr,er⟩ := rank_divide f t v.start g
  change flatten l.2=_ at er
  have am : get l.1=info f a := ((measured_parse_fragment_endpoints f t g v.start).2.2.2.2.1).trans (congrArg (info f) prefixText)
  have tail : (flatten l.2).drop v.old.length=b := by rw [er,restText,List.drop_left]
  have bm : get r.2=info f b := ((measured_parse_fragment_endpoints f l.2 gr v.old.length).2.2.2.2.2.1).trans (congrArg (info f) tail)
  have nv := new_tree f v.new
  obtain ⟨g',rep⟩ := (sequence_spec f).1 t _ v.start v.old.length g nv.1
  obtain ⟨change',oc,nc⟩ := lifted f a b v.old v.new
  refine ⟨g',?_,?_,?_,?_⟩
  · rw [prefixText,restText,List.drop_left,nv.2] at rep
    exact rep.trans after.symm
  · change applies (lift f (get l.1) (get r.2) _ _) _ _;rw [am,bm,before,after];exact change'
  · change (lift f (get l.1) (get r.2) _ _).old.length ≤ _;rw [am,bm];exact oc
  · change (lift f (get l.1) (get r.2) _ _).new.length ≤ _;rw [am,bm];exact nc
theorem solution (layers : List Layer) (x y : Tokens) (p : Patch)
    (old : represents layers x) (changeText : applies p x y) :
    let out := update layers p
    let passes := layers.map Prod.fst
    (out.1.map Prod.fst=passes) ∧ represents out.1 y ∧
    applies out.2 (IndexedFragmentKeys.topLayer x passes) (IndexedFragmentKeys.topLayer y passes) ∧
    (deltas layers p).length=layers.length+1 ∧
    ∀ i (hi : i < (deltas layers p).length),
      (deltas layers p)[i].1 ≤ p.old.length+2*i ∧ (deltas layers p)[i].2 ≤ p.new.length+2*i := by
  induction layers generalizing x y p with
  | nil =>
    refine ⟨rfl,trivial,changeText,rfl,?_⟩
    intro i hi;have z : i=0 := by simpa [deltas] using hi
    subst i;exact ⟨le_rfl,le_rfl⟩
  | cons layer layers ih =>
    rcases layer with ⟨f,t⟩
    obtain ⟨g,eq,rest⟩ := old
    obtain ⟨g',eq',new,oc,nc⟩ := step_spec f t g x y p eq changeText
    let z := levelStep f t p
    have ⟨maps,rep,final,lg,counts⟩ := ih (f.apply x) (f.apply y) z.2 rest new
    refine ⟨by simpa [update,z] using congrArg (List.cons f) maps,⟨g',eq',rep⟩,final,by simp [deltas,←lg,z],?_⟩
    intro i hi;cases i with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ i =>
      have hi' : i < (deltas layers z.2).length := by simpa [deltas,z] using hi
      have ⟨a,b⟩ := counts i hi'
      change (deltas layers z.2)[i].1 ≤ _ ∧ (deltas layers z.2)[i].2 ≤ _
      change z.2.old.length ≤ _ at oc
      change z.2.new.length ≤ _ at nc
      omega
