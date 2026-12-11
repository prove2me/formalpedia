-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_packed_route_plan
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:50:03.880528+00:00
-- url     : https://prove2.me/submissions/57947c49-cd4e-46d9-a37c-0344802b0aaf

import Definitions.hex_f3.hex_b2.Def_DynApproxIdx_Main_NativePackedRoutePlan

open DynApproxIdx.Main DynApproxIdx.Main.NativePackedRoutePlan
open DynApproxIdx.Main.NativeErrataRouting (catalog words)
open DynApproxIdx.Main.WeightedGroups (Tree)
open DynApproxIdx.Main.GroupRouting (Piece Route)

private theorem nextLeft (s : Seen) (p r : Handle×Piece) (a : Route) :
    decorate (s.left p r) a = decorate s ⟨a.lower,a.equal,a.upper++[p.2,r.2],a.steps+1⟩ := by
  simp [decorate,Seen.left,List.append_assoc,Nat.add_right_comm,Nat.add_assoc]

private theorem nextRight (s : Seen) (l p : Handle×Piece) (a : Route) :
    decorate (s.right l p) a = decorate s ⟨[l.2,p.2]++a.lower,a.equal,a.upper,a.steps+1⟩ := by
  simp [decorate,Seen.right,List.append_assoc,Nat.add_right_comm,Nat.add_assoc]

private theorem decorated (base : ℕ) (s : Seen) (t : Tree) :
    (rows base s t).map (fun (e,g)=>(e.address,g))=catalog base (decorate s) t := by
  induction t generalizing base s with
  | empty => rfl
  | node a x b ia ib =>
    simp only [rows,catalog,List.map_append,List.map_cons,List.map_nil,ia,ib]
    congr 2
    · congr 1
      funext route
      exact nextLeft s _ _ route
    · congr 1
      funext route
      exact nextRight s _ _ route

private theorem lengths (base : ℕ) (s : Seen) (t : Tree) (r : Entry×Route) (hr : r∈rows base s t) :
    r.1.lower.length=r.2.lower.length ∧ r.1.upper.length=r.2.upper.length ∧
    r.1.middle.isSome=r.2.equal.isSome ∧ r.1.total+2*s.depth=budget s+2*r.2.steps := by
  induction t generalizing base s with
  | empty =>
    simp only [rows,List.mem_singleton] at hr
    subst r
    simp [decorate,Entry.total,budget]
  | node a x b ia ib =>
    simp only [rows,List.mem_append,List.mem_singleton] at hr
    rcases hr with (eq|left)|right
    · subst r
      simp [decorate,Entry.total,budget]
      omega
    · obtain ⟨ll,uu,ee,bd⟩:=ia _ _ left
      refine ⟨ll,uu,ee,?_⟩
      simp only [budget,Seen.left,List.length_cons] at bd ⊢
      omega
    · obtain ⟨ll,uu,ee,bd⟩:=ib _ _ right
      refine ⟨ll,uu,ee,?_⟩
      simp only [budget,Seen.right,List.length_append,List.length_cons,List.length_nil] at bd ⊢
      omega

private theorem rowLength (base : ℕ) (s : Seen) (t : Tree) : words t=4*(rows base s t).length := by
  induction t generalizing base s with
  | empty => rfl
  | node a x b ia ib =>
    simp only [rows,words,List.length_append,List.length_cons,List.length_nil]
    have left := ia (base+4) (s.left (singleton base,Piece.one x) (subtree (base+4+words a),Piece.sub b))
    have right := ib (base+4+words a) (s.right (subtree (base+4),Piece.sub a) (singleton base,Piece.one x))
    omega

private theorem offset (base : ℕ) (s : Seen) (t : Tree) (i : ℕ) (r : Entry×Route)
    (hr : (rows base s t)[i]?=some r) : r.1.address=base+4*i := by
  induction t generalizing base s i with
  | empty =>
    cases i with
    | zero => simp [rows] at hr;subst r;rfl
    | succ i => simp [rows] at hr
  | node a x b ia ib =>
    cases i with
    | zero => simp [rows] at hr;subst r;rfl
    | succ i =>
      simp only [rows,List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_append] at hr
      split at hr
      next small =>
        have hit:=ia _ _ i hr
        omega
      next large =>
        have hit:=ib _ _ _ hr
        have size := rowLength (base+4) (s.left (singleton base,Piece.one x)
          (subtree (base+4+words a),Piece.sub b)) a
        omega

private theorem rootRegistered (resolve : Handle→Piece) (base : ℕ) (t : Tree)
    (ok : registry resolve base t) : resolve (subtree base)=.sub t := by
  cases t
  · exact ok
  · exact ok.1

private theorem agreesMap (resolve : Handle→Piece) (xs : List (Handle×Piece)) (ok : agrees resolve xs) :
    (xs.map Prod.fst).map resolve=xs.map Prod.snd := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact ok x hx

private theorem physical (resolve : Handle→Piece) (base : ℕ) (s : Seen) (t : Tree) (r : Entry×Route)
    (reg : registry resolve base t) (ls : agrees resolve s.lower) (rs : agrees resolve s.upper)
    (mem : r∈rows base s t) :
    r.1.lower.map resolve=r.2.lower ∧ r.1.upper.map resolve=r.2.upper ∧
    r.1.middle.map resolve=r.2.equal.map Piece.one := by
  induction t generalizing base s with
  | empty =>
    simp only [rows,List.mem_singleton] at mem
    subst r
    simp [decorate,agreesMap _ _ ls,agreesMap _ _ rs]
  | node a x b ia ib =>
    obtain ⟨_,pivot,left,right⟩:=reg
    have leftRoot := rootRegistered _ _ _ left
    have rightRoot := rootRegistered _ _ _ right
    simp only [rows,List.mem_append,List.mem_singleton] at mem
    rcases mem with (eq|l)|rr
    · subst r
      simp [decorate,agreesMap _ _ ls,agreesMap _ _ rs,pivot,leftRoot,rightRoot]
    · refine ia _ (s.left (singleton base,Piece.one x) (subtree (base+4+words a),Piece.sub b)) left ls ?_ l
      intro y hy
      simp only [Seen.left,List.mem_cons] at hy
      rcases hy with eq|eq|other
      · subst y;exact pivot
      · subst y;exact rightRoot
      · exact rs y other
    · refine ib _ (s.right (subtree (base+4),Piece.sub a) (singleton base,Piece.one x)) right ?_ rs rr
      intro y hy
      simp only [Seen.right,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hy
      rcases hy with other|eq|eq
      · exact ls y other
      · subst y;exact leftRoot
      · subst y;exact pivot

theorem solution : NativePackedRoutePlan.Spec := by
  exact ⟨decorated,lengths,offset,physical⟩
