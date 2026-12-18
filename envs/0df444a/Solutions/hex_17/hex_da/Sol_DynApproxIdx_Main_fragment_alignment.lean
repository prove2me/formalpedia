-- Prove2me | solution 1 for DynApproxIdx.Main.fragment_alignment
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:46:10.858876+00:00
-- url     : https://prove2.me/submissions/19376c52-8650-47c4-b8eb-0c54f4c4b146

import Definitions.hex_26.hex_02.Def_DynApproxIdx_Main_FragmentOracleIndex
open DynApproxIdx.Main

private def Guard (op : FragmentPass) (x y : ParseSymbol) : Prop :=
  match op with
  | .runs => x ≠ y
  | .half L => x ∉ L ∨ y ∈ L

private def Safe (op : FragmentPass) (a b : List ParseSymbol) :=
  ∀ u x y v, a = u++[x] → b = y::v → Guard op x y

private theorem remove_front {op a b c} (h : Safe op (a++b) c) : Safe op b c := by
  intro u x y v e g
  exact h (a++u) x y v (by rw [e,List.append_assoc]) g

private theorem remove_end {op a b c} (h : Safe op a (b++c)) : Safe op a b := by
  intro u x y v e g
  exact h u x y (v++c) e (by rw [g]; rfl)

private theorem first_run (x : ParseSymbol) (xs : List ParseSymbol) :
    ∃ k rs, parseRuns (x::xs) = (x,k)::rs := by
  rw [parseRuns]
  cases parseRuns xs with
  | nil => exact ⟨_,_,rfl⟩
  | cons z zs => rcases z with ⟨y,n⟩; by_cases e : x=y <;> simp [e]

private theorem runs_append (a b : List ParseSymbol) (h : Safe .runs a b) :
    parseRuns (a++b) = parseRuns a ++ parseRuns b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,parseRuns,ih (remove_front (a:=[x]) (b:=xs) h),parseRuns.eq_2 x xs]
    cases xs with
    | nil =>
      cases b with
      | nil => rfl
      | cons y ys =>
        have ne : x ≠ y := h [] x y ys rfl rfl
        obtain ⟨k,rs,e⟩ := first_run y ys
        simp [show parseRuns []=[] by rfl,e,ne]
    | cons y ys =>
      obtain ⟨k,rs,e⟩ := first_run y ys
      rw [e,List.cons_append]
      by_cases eq : x=y <;> simp [eq]

private theorem halves_append (L : Finset ParseSymbol) (a b : List ParseSymbol)
    (h : Safe (.half L) a b) : halfLevel L (a++b) = halfLevel L a ++ halfLevel L b := by
  induction a using halfLevel.induct L with
  | case1 => rfl
  | case2 x =>
    cases b with
    | nil => simp [halfLevel]
    | cons y ys =>
      have ok : x ∉ L ∨ y ∈ L := h [] x y ys rfl rfl
      have no : ¬(x∈L ∧ y∉L) := fun ⟨hx,hy⟩ => ok.elim (fun h' => h' hx) hy
      rw [List.cons_append,List.nil_append,halfLevel.eq_3,if_neg no]; rfl
  | case3 x y xs hit ih =>
    rw [List.cons_append,List.cons_append,halfLevel.eq_3,if_pos hit,halfLevel.eq_3 L x y xs,if_pos hit,
      ih (remove_front (a:=[x,y]) (b:=xs) h)]; rfl
  | case4 x y xs miss ih =>
    rw [List.cons_append,List.cons_append,halfLevel.eq_3,if_neg miss,halfLevel.eq_3 L x y xs,if_neg miss,
      ← List.cons_append,ih (remove_front (a:=[x]) (b:=y::xs) h)]; rfl

private theorem apply_append {op : FragmentPass} {a b : List ParseSymbol} (h : Safe op a b) :
    op.apply (a++b) = op.apply a ++ op.apply b := by
  cases op with
  | runs => simp only [FragmentPass.apply,runLevel,runs_append a b h,List.map_append]
  | half L => exact halves_append L a b h

private theorem safe_slice {op : FragmentPass} {s : List ParseSymbol} {l r : ℕ} (le : l≤r)
    (hs : Safe op (s.take l) (s.drop l)) :
    op.apply (s.take r) = op.apply (s.take l) ++ op.apply (layerSlice s l r) := by
  have seg : layerSlice s l r ++ s.drop r = s.drop l := by
    unfold layerSlice
    rw [show s.drop r = (s.drop l).drop (r-l) by rw [List.drop_drop,Nat.add_sub_of_le le],List.take_append_drop]
  rw [← seg] at hs
  rw [← apply_append (remove_end hs)]
  unfold layerSlice
  rw [List.take_drop,Nat.add_sub_of_le le,show s.take l = (s.take r).take l by rw [List.take_take]; simp [le],List.take_append_drop]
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


private theorem next_run (x : ParseSymbol) (xs : List ParseSymbol) (y : ParseSymbol) (tail : List ParseSymbol)
    (h : (takeInitial x xs).2 = y::tail) : x ≠ y := by
  induction xs with
  | nil => simp [takeInitial] at h
  | cons z zs ih =>
    by_cases e : x=z
    · subst z; simp [takeInitial] at h; exact ih h
    · simp [takeInitial,e] at h
      exact h.1 ▸ e

private theorem safe_end (op : FragmentPass) (rev : Bool) (pre xs : List ParseSymbol) :
    ∀ u x y v, pre ++ rowTokens (clipFragmentEnd op rev xs).1 = u ++ [x] →
      (clipFragmentEnd op rev xs).2 = y::v → if rev then Guard op y x else Guard op x y := by
  intro u x y v a b
  cases xs with
  | nil => simp [clipFragmentEnd] at b
  | cons z zs =>
    cases op with
    | runs =>
      simp only [clipFragmentEnd,rowTokens,List.replicate_succ',← List.append_assoc] at a
      have e : z=x := by simpa using congrArg List.getLast? a
      subst x
      have ne := next_run z zs y v b
      cases rev <;> simp [Guard,ne,Ne.symm ne]
    | half L =>
      cases rev <;> by_cases e : z∈L <;> simp [clipFragmentEnd,e,rowTokens,Guard] at a b ⊢
      all_goals first
        | have h : z=x := by simpa using congrArg List.getLast? a
          subst x; simp [e]
        | rw [← b.1]; simp [e]
        | rw [← a.2]; simp [e]

private theorem left_safe (op : FragmentPass) (rev : Bool) (s : List ParseSymbol) (l : ℕ) :
    let p := l + fragmentHold op rev (s.drop l)
    ∀ u x y v, s.take p = u++[x] → s.drop p = y::v →
      if rev then Guard op y x else Guard op x y := by
  intro p u x y v h g
  have eq := end_cut op rev (s.drop l)
  unfold p fragmentHold at h g
  rw [List.take_add] at h
  rw [←List.drop_drop] at g
  generalize e : rowTokens (clipFragmentEnd op rev (s.drop l)).1 = a at h g eq
  rw [←eq,List.take_left] at h
  rw [←eq,List.drop_left] at g
  exact safe_end op rev (s.take l) (s.drop l) u x y v (by rw [e]; exact h) g

private theorem right_safe (op : FragmentPass) (s : List ParseSymbol) (r : ℕ) (hr : r ≤ s.length) :
    Safe op (s.take (r-fragmentHold op true (s.take r).reverse)) (s.drop (r-fragmentHold op true (s.take r).reverse)) := by
  intro u x y v a b
  have eq := left_safe op true s.reverse (s.length-r) v.reverse y x u.reverse
  rw [←List.reverse_take,List.take_reverse,List.drop_reverse,
    show s.length-(s.length-r+fragmentHold op true (s.take r).reverse)=r-fragmentHold op true (s.take r).reverse by omega,
    a,b] at eq
  exact eq (by simp) (by simp)

private theorem hold_take (op : FragmentPass) (rev : Bool) (s : List ParseSymbol) (n : ℕ) :
    fragmentHold op rev (s.take n) = min n (fragmentHold op rev s) := by
  cases n with
  | zero => simp [fragmentHold,clipFragmentEnd,rowTokens]
  | succ n =>
    cases s with
    | nil => simp [fragmentHold,clipFragmentEnd,rowTokens]
    | cons x xs =>
      cases op with
      | runs => simp [fragmentHold,clipFragmentEnd,rowTokens,takeInitial_prefix] <;> omega
      | half L => cases rev <;> by_cases e : x ∈ L <;> simp [fragmentHold,clipFragmentEnd,rowTokens,e]

private theorem clip_residual (op : FragmentPass) (rev : Bool) (s : List ParseSymbol) :
    (clipFragmentEnd op rev s).2 = s.drop (fragmentHold op rev s) := by
  have eq := end_cut op rev s
  exact (List.drop_left (l₁:=rowTokens (clipFragmentEnd op rev s).1)
    (l₂:=(clipFragmentEnd op rev s).2)).symm.trans (congrArg (List.drop (fragmentHold op rev s)) eq)

private theorem middle (op : FragmentPass) (s : List ParseSymbol) (l r : ℕ) (lo : l≤r) (hi : r ≤ s.length) :
    (fragmentCut op (layerSlice s l r)).middle =
      layerSlice s (l+fragmentHold op false (s.drop l)) (r-fragmentHold op true (s.take r).reverse) := by
  let a := fragmentHold op false (s.drop l)
  let b := fragmentHold op true (s.take r).reverse
  let z := (clipFragmentEnd op false (layerSlice s l r)).2
  have eq : z = (s.take r).drop (l+a) := by
    unfold z layerSlice
    rw [clip_residual,hold_take,List.take_drop,Nat.add_sub_of_le lo,List.drop_drop]
    by_cases e : a ≤ r-l
    · rw [Nat.min_eq_right e]
    · rw [Nat.min_eq_left (show r-l ≤ a by omega),Nat.add_sub_of_le lo,
        List.drop_eq_nil_of_le (by simp),List.drop_eq_nil_of_le (by rw [List.length_take];omega)]
  have h : z.reverse = (s.take r).reverse.take (r-(l+a)) := by
    rw [eq,List.take_reverse,List.length_take,Nat.min_eq_left hi]
    by_cases e : l+a≤r
    · rw [Nat.sub_sub_self e]
    · rw [List.drop_eq_nil_of_le (by rw [List.length_take];omega),List.drop_eq_nil_of_le (by rw [List.length_take];omega)]
  change (clipFragmentEnd op true z.reverse).2.reverse = _
  rw [clip_residual,show fragmentHold op true z.reverse = min (r-(l+a)) b by rw [h,hold_take],
      List.reverse_drop,List.reverse_reverse,List.length_reverse,eq,List.length_drop,List.length_take,Nat.min_eq_left hi]
  change ((s.take r).drop (l+a)).take _ = (s.drop (l+a)).take (r-b-(l+a))
  rw [List.take_drop,List.take_take,List.take_drop]
  by_cases e : l+a≤r
  · congr 2; omega
  · simp [show r-(l+a)=0 by omega,show r-b-(l+a)=0 by omega]

theorem solution (op : FragmentPass) (xs : List ParseSymbol) (l r : ℕ) (lo : l≤r) (hi : r≤xs.length) :
    let x := lookupLeftCut op xs l
    let y := lookupRightCut op xs r
    y ≤ (op.apply xs).length ∧
      layerSlice (op.apply xs) (min x y) y = retainedFragment op (layerSlice xs l r) := by
  let p := l + fragmentHold op false (xs.drop l)
  let q := r - fragmentHold op true (xs.take r).reverse
  have sp : Safe op (xs.take p) (xs.drop p) := left_safe op false xs l
  have sq : Safe op (xs.take q) (xs.drop q) := right_safe op xs r hi
  have qle : q ≤ xs.length := by unfold q; omega
  have parts := safe_slice qle sq
  rw [List.take_length] at parts
  unfold retainedFragment
  rw [middle op xs l r lo hi]
  change (op.apply (xs.take q)).length ≤ (op.apply xs).length ∧
    layerSlice (op.apply xs) (min (op.apply (xs.take p)).length (op.apply (xs.take q)).length) (op.apply (xs.take q)).length =
      op.apply (layerSlice xs p q)
  rw [parts]
  constructor
  · simp
  by_cases e : p≤q
  · have eq := safe_slice e sp
    rw [eq]
    simp only [layerSlice,List.length_append,Nat.min_eq_left (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.append_assoc,List.drop_left,List.take_left]
  · have eq := safe_slice (show q≤p by omega) sq
    rw [eq,List.length_append,Nat.min_eq_right (Nat.le_add_right _ _)]
    simp [layerSlice,Nat.sub_eq_zero_of_le (show q≤p by omega)]
    cases op <;> rfl
