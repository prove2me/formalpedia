-- Prove2me | Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep
-- name    : DynApproxIdx_Main_NativeSweep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:20:00.580784+00:00
-- url     : https://prove2.me/theorems/8517c1b9-00ef-5362-b15b-b4eb3afb8ab3
-- title:
--   Logical states and instruction-block transitions of the balanced bucket sweep
-- statement:
--   A cursor specifies a descending weight, the pending and stable interval stacks, and the lower weight buckets. Transitions model entry to a weight, splitting or retaining an interval at that weight, redistribution into lower buckets, and entry to the output routine. A trace records the partition and weight invariants at every boundary and sums the charges of its transitions. The order of prepending to buckets agrees with the native linked-list program.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, §6.1, pp. 22–23, Lemma 6.1 and Claim 6.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_3e.hex_63.Def_DynApproxIdx_Main_BalancedOracleProgram
import Definitions.hex_73.hex_c6.Def_DynApproxIdx_Main_BalancedRefinement

namespace DynApproxIdx.Main.NativeSweep
open BalancedRefinement

abbrev Bins := ℕ → List Seg

def insertPieces (f : ℕ → ℕ → ℕ) (B : Bins) (pieces : List Seg) : Bins :=
  pieces.foldl (fun bins I => Function.update bins (wt f I) (I :: bins (wt f I))) B

inductive Cursor where
  | level (v : ℕ) (B : Bins)
  | grow (v : ℕ) (todo held : List Seg) (B : Bins)
  | lower (v : ℕ) (held : List Seg) (B : Bins)
  | report (v : ℕ) (todo held : List Seg) (B : Bins)

structure View where
  v : ℕ
  todo : List Seg
  held : List Seg
  bins : Bins

def Cursor.view : Cursor → View
  | .level v B => ⟨v,B v,[],B⟩
  | .grow v T H B | .report v T H B => ⟨v,T,H,B⟩
  | .lower v H B => ⟨v,[],H,B⟩

def View.entries (s : View) := (s.todo ++ s.held) ++ descendingBuckets s.bins s.v

structure Good (m lam : ℕ) (f : ℕ → ℕ → ℕ) (s : View) : Prop where
  bound : s.v ≤ lam
  part : IsIntervalPartition m s.entries
  top : ∀ I ∈ s.todo ++ s.held, wt f I = s.v
  stable : ∀ I ∈ s.held, ¬canSplit m f I
  buckets : ∀ j < s.v, ∀ I ∈ s.bins j, wt f I = j

/-- Each constructor covers a contiguous portion of the native program. The index is
its charge in units of one binary search plus constant-time bucket work. -/
inductive Move (k m : ℕ) (f : ℕ → ℕ → ℕ) : Cursor → Cursor → ℕ → Prop where
  | levelBig (v B) (big : k < (B v).length) :
      Move k m f (.level v B) (.report v (B v) [] B) (k+2)
  | levelSmall (v B) (small : (B v).length ≤ k) :
      Move k m f (.level v B) (.grow v (B v) [] B) (k+2)
  | stop (v T H B) (big : k < T.length + H.length) :
      Move k m f (.grow v T H B) (.report v T H B) 1
  | finish (v H B) (small : H.length ≤ k) :
      Move k m f (.grow (v+1) [] H B) (.lower (v+1) H B) 1
  | split (v I T H B) (small : (I::T).length + H.length ≤ k) (s : canSplit m f I) :
      Move k m f (.grow v (I::T) H B)
        (.grow v ((pivot m f I,I.2)::T) ((I.1,pivot m f I)::H) B) 1
  | hold (v I T H B) (small : (I::T).length + H.length ≤ k) (s : ¬canSplit m f I) :
      Move k m f (.grow v (I::T) H B) (.grow v T (I::H) B) 1
  | descend (v B) : Move k m f (.lower (v+1) [] B) (.level v B) 1
  | fragment (v I H B) :
      Move k m f (.lower (v+1) (I::H) B) (.lower (v+1) H (insertPieces f B (smaller m f I))) 1

/-- A trace carries partition and weight invariants at every instruction-block boundary. -/
inductive Trace (k m lam : ℕ) (f : ℕ → ℕ → ℕ) : Cursor → Cursor → ℕ → Prop where
  | refl (a) : Trace k m lam f a a 0
  | step {a b c u t} (good : Good m lam f a.view) (good' : Good m lam f b.view)
      (move : Move k m f a b u) (tail : Trace k m lam f b c t) : Trace k m lam f a c (u+t)

def initial (m : ℕ) (f : ℕ → ℕ → ℕ) : Cursor :=
  let v := f 0 m
  .level v (fun j => if j = v then [(0,m)] else [])

end DynApproxIdx.Main.NativeSweep


