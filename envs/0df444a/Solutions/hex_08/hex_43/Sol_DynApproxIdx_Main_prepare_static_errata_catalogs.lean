-- Prove2me | solution 1 for DynApproxIdx.Main.prepare_static_errata_catalogs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:12:39.434943+00:00
-- url     : https://prove2.me/submissions/f2d50a83-ec46-4e68-955a-11e4ff6d59e6

import Definitions.hex_55.hex_8c.Def_DynApproxIdx_Main_StaticTerminalCatalogs
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.ErrataQueries DynApproxIdx.Main.StaticCatalogs
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting

private theorem self_handle (t : Tree) : Piece.sub t ∈ handles t := by cases t <;> simp [handles]

private theorem handle_ok (t : Tree) (d : ℕ) :
    (∀ p∈(route d t).lower, p∈handles t) ∧ (∀ p∈(route d t).upper, p∈handles t) ∧
    ∀ i∈(route d t).equal.toList, i∈contents t := by
  induction t with
  | empty => simp [route]
  | node a i b ha hb =>
    have sa := self_handle a
    have sb := self_handle b
    simp only [handles,contents,List.mem_append,List.mem_cons,List.mem_singleton,List.mem_nil_iff,
      or_false] at ⊢
    by_cases h : d < i.1
    · simp only [route,if_pos h,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false]
      grind
    · by_cases j : i.1 < d
      · simp only [route,if_neg h,if_pos j,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false]
        grind
      · simp only [route,if_neg h,if_neg j,List.mem_cons,List.mem_nil_iff,or_false,Option.toList_some]
        grind

private theorem supported_payload (bs : List Bucket) (d : ℕ) :
    (∀ y∈payloads bs (splitAt bs d).lower, y∈groups bs) ∧
    (∀ y∈payloads bs (splitAt bs d).upper, y∈groups bs) ∧
    ∀ i∈(splitAt bs d).equal.toList, i∈contents (hierarchy bs) := by
  obtain ⟨l,u,e⟩ := handle_ok (hierarchy bs) d
  refine ⟨?_,?_,e⟩
  · intro y h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨p,l _ hp,rfl⟩
  · intro y h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨p,u _ hp,rfl⟩

private theorem pattern_length (r p : Word) (q : Word) (h : q∈patterns r p) :
    q.length ≤ p.length+1 := by
  let d := lcp r p
  have full := List.take_append_drop d p
  have len := congrArg List.length full
  cases hR : r.drop d with
  | nil => simp [patterns,←show lcp r p=d by rfl,hR,d] at h
  | cons b rr =>
    cases hP : p.drop d with
    | nil => change q∈(match r.drop d,p.drop d with | b::_,a::ps => [p.take d ++ ps,p.take d++b::a::ps,p.take d++b::ps] | _,_ => []) at h
             simp [hR,hP] at h
    | cons a ps =>
      change q∈(match r.drop d,p.drop d with | b::_,a::ps => [p.take d ++ ps,p.take d++b::a::ps,p.take d++b::ps] | _,_ => []) at h
      rw [hR,hP] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rw [List.length_append,hP,List.length_cons] at len
      rcases h with rfl|rfl|rfl <;> simp only [List.length_append,List.length_cons] <;> omega

private theorem support_calls (r p : Word) (db : List Entry) (c : Call) (mem : c∈batch r p db) :
    Supports (family r db) c ∧
    (match c with | .all _ => True | .less q _ => q.length≤p.length+1 | .same q _ => q.length < p.length) := by
  let bs := depthCatalogs r db
  let d := lcp r p
  let h := splitAt bs d
  have ⟨dl,du,de⟩ := supported_payload bs d
  rcases List.mem_append.mp mem with mem|mem
  · rcases List.mem_append.mp mem with mem|mem
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp mem
      refine ⟨?_,Nat.le_succ _⟩
      change transform (copies r) ys ∈ _ ++ _ ++ _ ++ _
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ys,dl ys hy,rfl⟩)))
    · obtain ⟨ys,hy,m⟩ := List.mem_flatMap.mp mem
      have hy' := du ys hy
      unfold late at m
      split at m
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨List.mem_append_left _ hy',trivial⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
        exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy')),pattern_length r p q hq⟩
  · obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp mem
    let ys := suffixes i.1 (contentsOf bs i.1)
    have ysMem : ys∈depthSuffixes bs := List.mem_map.mpr ⟨i,de _ hi,rfl⟩
    change c∈sameDepth (p.drop d) ys at m
    cases ep : p.drop d with
    | nil =>
      rw [ep] at m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨List.mem_append_right _ ysMem,trivial⟩
    | cons x ps =>
      rw [ep] at m
      let sy := symbolBins ys
      have ⟨sl,su,se⟩ := supported_payload sy (x+1)
      have plen := congrArg List.length ep
      simp only [List.length_drop,List.length_cons] at plen
      rcases List.mem_append.mp m with mm|mm
      · obtain ⟨z,hz,mc⟩ := List.mem_flatMap.mp mm
        have zm : z ∈ (depthSuffixes bs).flatMap (fun x => groups (symbolBins x)) :=
          List.mem_flatMap.mpr ⟨ys,ysMem,(List.mem_append.mp hz).elim (sl z) (su z)⟩
        have tm := List.mem_map_of_mem (f:=transform tails) zm
        rcases List.mem_cons.mp mc with e|mc
        · subst c;exact ⟨List.mem_append_left _ (List.mem_append_right _ zm),by omega⟩
        · rcases List.mem_cons.mp mc with e|mc
          · subst c;exact ⟨List.mem_append_right _ tm,by simp;omega⟩
          · obtain rfl := List.mem_singleton.mp mc
            exact ⟨List.mem_append_right _ tm,by omega⟩
      · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mm
        refine ⟨List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨ys,ysMem,List.mem_map.mpr ⟨a,se _ ma,rfl⟩⟩,rfl⟩,by omega⟩

private theorem layer_present (lower : Word → List Entry → List Slice)
    (keep : List Entry → List (List Entry)) (m f : ℕ) (p : Word) (db : List Entry)
    (bounds : p.length ≤ f ∧ f ≤ m)
    (small : ∀ q : Word, q.length ≤ m+1 → ∀ xs, ∀ s∈lower q xs, s.catalog∈keep xs) :
    ∀ s∈layer lower f p db, s.catalog ∈ prepareLayer keep m db := by
  induction m generalizing f p db with
  | zero =>
    have ef : f=0 := by omega
    subst f
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact .head _
  | succ m ih =>
    cases f with
    | zero =>
      intro s hs
      obtain rfl := List.mem_singleton.mp hs
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      exact .head _
    | succ f =>
      intro s hs
      obtain ⟨c,hc,sl⟩ := List.mem_flatMap.mp hs
      have ⟨allowed,sz⟩ := support_calls _ _ _ _ hc
      cases c with
      | all ys =>
        obtain rfl := List.mem_singleton.mp sl
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ allowed))
      | less q ys =>
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨ys,allowed,small q (by omega) ys _ sl⟩))
      | same q ys =>
        have childProof := ih f q ys ⟨by omega,by omega⟩ (fun w h => small w (by omega)) s sl
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ys,allowed,childProof⟩)

theorem solution (k m : ℕ) (db : List Entry) :
    ∀ p : Word, p.length ≤ m → ∀ s∈locate k p db, s.catalog ∈ prepare k m db := by
  induction k generalizing m db with
  | zero =>
    intro p _ s h
    obtain rfl := List.mem_singleton.mp h
    exact .head _
  | succ k ih =>
    intro p h
    exact layer_present (locate k) (prepare k (m+1)) m p.length p db ⟨le_rfl,h⟩
      (fun q h xs => ih (m+1) xs q h)
