-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_emission_semantics
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T14:39:31.943584+00:00
-- url     : https://prove2.me/submissions/cfa740cb-c8a1-4deb-9cb5-c329c5f65266

import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice
import Definitions.hex_e6.hex_bb.Def_DynApproxIdx_Main_NativeRunBoundaries
import Definitions.hex_11.hex_03.Def_DynApproxIdx_Main_NativeRunEmissionSemantics

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.LocalParseSplice (mergeRuns)
open DynApproxIdx.Main.NativeRunEmissionSemantics

theorem parseRuns_replicate_append (x : ParseSymbol) (n : ℕ)
    (s : List ParseSymbol) :
    parseRuns (List.replicate (n+1) x ++ s) = prependRunRow (x,n+1) (parseRuns s) := by
  induction n with
  | zero =>
    change parseRuns (x::s) = prependRunRow (x,1) (parseRuns s)
    cases h : parseRuns s with
    | nil => simp [parseRuns, prependRunRow, h]
    | cons b bs =>
      rcases b with ⟨y,m⟩
      by_cases hx : x = y <;> simp [parseRuns, prependRunRow, h, hx, Nat.add_assoc, Nat.add_comm] <;> omega
  | succ n ih =>
    have hrep : List.replicate (n+2) x = x :: List.replicate (n+1) x := by
      calc
        List.replicate (n+2) x = List.replicate (Nat.succ (n+1)) x := by congr 1 <;> omega
        _ = x :: List.replicate (n+1) x := by simp [List.replicate_succ]
    rw [hrep, List.cons_append]
    simp only [parseRuns]
    rw [ih]
    cases h : parseRuns s with
    | nil => simp [prependRunRow, h]
    | cons b bs =>
      rcases b with ⟨y,m⟩
      by_cases hx : x = y <;> simp [parseRuns, prependRunRow, h, ih, hx, Nat.add_assoc, Nat.add_comm] <;> omega

theorem parseRuns_cons (x : ParseSymbol) (s : List ParseSymbol) :
    parseRuns (x::s) = prependRunRow (x,1) (parseRuns s) := by
  cases h : parseRuns s with
  | nil => simp [parseRuns, prependRunRow, h]
  | cons b bs =>
    rcases b with ⟨y,m⟩
    by_cases hxy : x=y <;> simp [parseRuns, prependRunRow, h, hxy, Nat.add_comm]

def NoAdj : List (ParseSymbol × ℕ) → Prop
  | [] => True
  | [_] => True
  | a::b::xs => a.1 ≠ b.1 ∧ NoAdj (b::xs)

theorem mergeRuns_cons_ne (a b : ParseSymbol × ℕ) (as rhs : List (ParseSymbol × ℕ))
    (h : a.1 ≠ b.1) :
    mergeRuns (a::b::as) rhs = a :: mergeRuns (b::as) rhs := by
  cases hr : as.reverse with
  | nil => simp [mergeRuns, joinRunEnds, closeParseCursor, List.reverse_cons, hr, h]
  | cons c cs => simp [mergeRuns, joinRunEnds, closeParseCursor, List.reverse_cons, List.reverse_append, hr, h]

theorem mergeRuns_increment_head (x : ParseSymbol) (m k : ℕ)
    (rest rhs : List (ParseSymbol × ℕ))
    (h : rest.head?.map Prod.fst ≠ some x) :
    mergeRuns ((x,m+k)::rest) rhs = prependRunRow (x,k) (mergeRuns ((x,m)::rest) rhs) := by
  cases rest with
  | nil =>
    cases rhs with
    | nil => simp [mergeRuns, joinRunEnds, closeParseCursor, prependRunRow] <;> omega
    | cons b bs =>
      by_cases hxb : x=b.1 <;> simp [mergeRuns, joinRunEnds, closeParseCursor, prependRunRow, hxb] <;> omega
  | cons b bs =>
    have hb : x ≠ b.1 := by
      intro heq
      apply h
      simp [heq]
    rw [mergeRuns_cons_ne _ _ _ _ hb, mergeRuns_cons_ne _ _ _ _ hb]
    simp [prependRunRow, Nat.add_comm] <;> omega

theorem prependRunRow_noAdj (a : ParseSymbol × ℕ) (rows : List (ParseSymbol × ℕ))
    (h : NoAdj rows) : NoAdj (prependRunRow a rows) := by
  cases rows with
  | nil => simp [NoAdj, prependRunRow]
  | cons b bs =>
    cases bs with
    | nil => by_cases heq : a.1=b.1 <;> simp [NoAdj, prependRunRow, heq]
    | cons c cs =>
      rcases h with ⟨hbc,hrest⟩
      by_cases heq : a.1=b.1 <;> simp [NoAdj, prependRunRow, heq, hbc, hrest]

theorem parseRuns_noAdj (s : List ParseSymbol) : NoAdj (parseRuns s) := by
  induction s with
  | nil => simp [parseRuns, NoAdj]
  | cons a as ih =>
    rw [parseRuns_cons]
    exact prependRunRow_noAdj (a,1) (parseRuns as) ih

theorem prependRunRow_head (a : ParseSymbol × ℕ) (rows : List (ParseSymbol × ℕ)) :
    (prependRunRow a rows).head?.map Prod.fst = some a.1 := by
  cases rows with
  | nil => simp [prependRunRow]
  | cons b bs => by_cases heq : a.1=b.1 <;> simp [prependRunRow, heq]

theorem mergeRuns_head (a : ParseSymbol × ℕ) (as rhs : List (ParseSymbol × ℕ))
    (h : NoAdj (a::as)) : (mergeRuns (a::as) rhs).head?.map Prod.fst = some a.1 := by
  cases as with
  | nil =>
    have heq : mergeRuns [a] rhs = prependRunRow a rhs := rfl
    rw [heq]
    exact prependRunRow_head a rhs
  | cons b bs =>
    have hab := h.1
    rw [mergeRuns_cons_ne a b bs rhs hab]
    rfl

theorem prepend_mergeRuns (a : ParseSymbol × ℕ) (rows rhs : List (ParseSymbol × ℕ))
    (h : NoAdj rows) :
    prependRunRow a (mergeRuns rows rhs) = mergeRuns (prependRunRow a rows) rhs := by
  cases rows with
  | nil =>
    have hnil : mergeRuns [] rhs = rhs := rfl
    have hsingle : mergeRuns [a] rhs = prependRunRow a rhs := rfl
    rw [hnil]
    change prependRunRow a rhs = mergeRuns [a] rhs
    rw [hsingle]
  | cons b bs =>
    cases bs with
    | nil =>
      by_cases heq : a.1=b.1
      · rcases a with ⟨x,k⟩
        cases b with
        | mk y m =>
          simp only at heq
          subst y
          simpa [prependRunRow, Nat.add_comm] using
            (mergeRuns_increment_head x m k [] rhs (by simp)).symm
      · have hpr : prependRunRow a [b] = a::[b] := by simp [prependRunRow, heq]
        rw [hpr, mergeRuns_cons_ne a b [] rhs heq]
        have hhead := mergeRuns_head b [] rhs (by simp [NoAdj])
        cases hr : mergeRuns [b] rhs with
        | nil => simp [hr] at hhead
        | cons z zs =>
          have hzb : z.1=b.1 := by simpa [hr] using hhead
          simp [prependRunRow, hr, hzb, heq]
    | cons c cs =>
      rcases h with ⟨hNo, hTail⟩
      by_cases heq : a.1=b.1
      · rcases a with ⟨x,k⟩
        cases b with
        | mk y m =>
          simp only at heq
          subst y
          have hfirst : (c::cs).head?.map Prod.fst ≠ some x := by
            intro hc
            apply hNo
            simpa using hc.symm
          simpa [prependRunRow, Nat.add_comm] using
            (mergeRuns_increment_head x m k (c::cs) rhs hfirst).symm
      · have hpr : prependRunRow a (b::c::cs) = a::b::c::cs := by simp [prependRunRow, heq]
        rw [hpr, mergeRuns_cons_ne a b (c::cs) rhs heq]
        have hhead := mergeRuns_head b (c::cs) rhs ⟨hNo,hTail⟩
        cases hr : mergeRuns (b::c::cs) rhs with
        | nil => simp [hr] at hhead
        | cons z zs =>
          have hzb : z.1=b.1 := by simpa [hr] using hhead
          simp [prependRunRow, hr, hzb, heq]

theorem parseRuns_append_replicate (s : List ParseSymbol) (x : ParseSymbol) (n : ℕ) :
    parseRuns (s ++ List.replicate (n+1) x) = mergeRuns (parseRuns s) [(x,n+1)] := by
  induction s with
  | nil =>
    simpa [parseRuns, prependRunRow, mergeRuns, joinRunEnds, closeParseCursor, List.replicate_succ] using
      (parseRuns_replicate_append x n [])
  | cons a as ih =>
    rw [List.cons_append, parseRuns_cons, ih, parseRuns_cons]
    exact prepend_mergeRuns (a,1) (parseRuns as) [(x,n+1)] (parseRuns_noAdj as)

theorem parseRuns_expandEdge_left (x : ParseSymbol) (n : ℕ) (hn : 0<n)
    (s : List ParseSymbol) :
    parseRuns (List.replicate n x ++ s) = mergeRuns [(x,n)] (parseRuns s) := by
  cases n with
  | zero => omega
  | succ k =>
    have hsingle : mergeRuns [(x,k+1)] (parseRuns s) = prependRunRow (x,k+1) (parseRuns s) := rfl
    rw [hsingle]
    simpa using parseRuns_replicate_append x k s

theorem parseRuns_expandEdge_right (s : List ParseSymbol) (x : ParseSymbol) (n : ℕ) (hn : 0<n) :
    parseRuns (s ++ List.replicate n x) = mergeRuns (parseRuns s) [(x,n)] := by
  cases n with
  | zero => omega
  | succ k => simpa using parseRuns_append_replicate s x k

theorem mergeRuns_nil_left (rhs : List (ParseSymbol × ℕ)) : mergeRuns [] rhs = rhs := rfl

theorem mergeRuns_nil_right (lhs : List (ParseSymbol × ℕ)) : mergeRuns lhs [] = lhs := by
  cases hr : lhs.reverse with
  | nil =>
    have hl : lhs=[] := by simpa using congrArg List.reverse hr
    simp [mergeRuns, joinRunEnds, closeParseCursor, hl]
  | cons b bs =>
    have hl : lhs=bs.reverse++[b] := by
      have h := congrArg List.reverse hr
      simpa using h
    simp [mergeRuns, joinRunEnds, closeParseCursor, hl, prependRunRow]

theorem parseRuns_edges (l r : Option (ParseSymbol × ℕ)) (s : List ParseSymbol)
    (hl : ∀ x n, l=some (x,n) → 0<n) (hr : ∀ x n, r=some (x,n) → 0<n) :
    parseRuns (expandRunEdge l ++ s ++ expandRunEdge r) =
      mergeRuns (mergeRuns l.toList (parseRuns s)) r.toList := by
  cases l with
  | none =>
    cases r with
    | none => simp [expandRunEdge, mergeRuns_nil_left, mergeRuns_nil_right]
    | some row =>
      rcases row with ⟨y,n⟩
      have hn := hr y n rfl
      simpa [expandRunEdge, mergeRuns_nil_left] using parseRuns_expandEdge_right s y n hn
  | some row =>
    rcases row with ⟨x,m⟩
    have hm := hl x m rfl
    cases r with
    | none =>
      simpa [expandRunEdge, mergeRuns_nil_right] using parseRuns_expandEdge_left x m hm s
    | some row =>
      rcases row with ⟨y,n⟩
      have hn := hr y n rfl
      calc
        parseRuns (expandRunEdge (some (x,m)) ++ s ++ expandRunEdge (some (y,n))) =
            parseRuns ((List.replicate m x ++ s) ++ List.replicate n y) := by simp [expandRunEdge, List.append_assoc]
        _ = mergeRuns (parseRuns (List.replicate m x ++ s)) [(y,n)] :=
            parseRuns_expandEdge_right (List.replicate m x ++ s) y n hn
        _ = mergeRuns (mergeRuns [(x,m)] (parseRuns s)) [(y,n)] := by
            rw [parseRuns_expandEdge_left x m hm s]

theorem emit_runs_symbols (left right : Option (ParseSymbol × ℕ)) (s : List ParseSymbol)
    (hl : ∀ x n, left=some (x,n) → 0<n) (hr : ∀ x n, right=some (x,n) → 0<n) :
    LocalParseSplice.emit FragmentPass.runs left right s =
      runLevel (expandRunEdge left ++ s ++ expandRunEdge right) := by
  unfold LocalParseSplice.emit runLevel
  rw [← parseRuns_edges left right s hl hr]

theorem solution : NativeRunEmissionSemantics.Spec := by
  intro left right s hl hr
  exact emit_runs_symbols left right s hl hr

