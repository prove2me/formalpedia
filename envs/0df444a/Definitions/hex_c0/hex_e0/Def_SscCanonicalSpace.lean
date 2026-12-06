-- Prove2me | Definitions.hex_c0.hex_e0.Def_SscCanonicalSpace
-- name    : SscCanonicalSpace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:37.814072+00:00
-- url     : https://prove2.me/theorems/c0e0d416-799f-5d0d-a7b5-974a195ca539
-- title:
--   Memory of the canonicality machine
-- statement:
--   Bound query words, saved state and the machine input by a fixed polynomial in the matrix dimensions.

import Definitions.hex_9c.hex_3d.Def_SscCanonicalTests

namespace Ssc.CanonicalTask

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask CoverTests CoverQueryTask

def envelope (B : ℕ) := 2*tripleBound (rowBound B)+1+tripleBound (2*B+2)+tripleBound (B+1)+2*B+4

theorem envelopePower : ∃e,∀B,2≤B → envelope B≤B^e := by
  let N := Bound.size
  let t := Bound.const 2
  let u := Bound.const 1
  let dbl := fun (x : Bound)=>Bound.mul t x
  let triple := fun (x : Bound)=>Bound.mul (.const 3) (.add (dbl x) u)
  let row := Bound.mul N (.add (dbl N) u)
  let all_ := Bound.add (.add (.add (.add (.add (dbl (triple row)) u) (triple (.add (dbl N) t))) (triple (.add N u))) (dbl N)) (.const 4)
  obtain ⟨e,bound⟩ := all_.power
  exact ⟨e,fun B big=>by simpa only [all_,row,triple,dbl,N,t,u,envelope,tripleBound,rowBound,Bound.eval] using bound B big⟩

abbrev machinePoint {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :=
  point (context sets) (write S) z (count S sets) (bad sets S z)
abbrev memo {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :=
  savedState (write S) z (bad sets S z)
abbrev guestInput {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :=
  threeWords (context sets) (serialize (atNumber sets S z)) []
abbrev guestOutput {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z : ℕ) :=
  threeWords (context sets) [yes sets S z] []

theorem markSize (i n : ℕ) : (marker i n).length≤1 := by unfold marker; split <;> decide

theorem room {n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (z B H : ℕ)
    (big : 2≤B) (hn : n≤B) (hm : m≤B) (enough : envelope B≤H) (inside : z≤count S sets) :
    Fits (threeWords (context sets) (write S) []) H ∧ Fits (machinePoint sets S z) H ∧
    Fits (guestInput sets S z) H ∧ Fits (guestOutput sets S z) H ∧
    (memo sets S z).length≤H ∧ Fits (TapeCall.wrapped (guestInput sets S z) (memo sets S z)) H ∧
    Fits (TapeCall.wrapped (guestOutput sets S z) (memo sets S z)) H := by
  let q := atNumber sets S z
  let X := context sets
  let saved := memo sets S z
  have card := (card_finset_fin_le S).trans hm
  have zlim : z≤2*B+2 := by change z≤m+S.card+1 at inside; omega
  have ctx := ctxSize sets hn hm
  have query := querySize q.window q.allowed q.quota (B:=B+1) (by omega) (by omega) ((within sets S z).2.trans (by omega))
  have sLen : (write S).length=m := by simp [write]
  have mem : saved.length≤tripleBound (2*B+2) := rawSize _ _ _ (sLen.le.trans (by omega)) ((lengthNat z).le.trans zlim) (by simp)
  have combined : (framed X saved).length≤H := by
    rw [DirectoryBudget.frameLength]; unfold envelope at enough
    dsimp only [X]; omega
  have tag := markSize z (count S sets)
  unfold envelope at enough
  have raw : Fits (threeWords X (write S) []) H := RecursiveDriver.fit3 (by dsimp [X]; omega) (by omega) (Nat.zero_le _)
  have node : Fits (machinePoint sets S z) H := RecursiveDriver.fit3 (by omega) (show saved.length≤H by omega) (tag.trans (by omega))
  have input : Fits (guestInput sets S z) H := RecursiveDriver.fit3 (by omega) (query.trans (by omega)) (Nat.zero_le _)
  have output : Fits (guestOutput sets S z) H := RecursiveDriver.fit3 (by omega) (by change 1≤H; omega) (Nat.zero_le _)
  have packedInput : Fits (TapeCall.wrapped (guestInput sets S z) saved) H := by
    intro j; fin_cases j
    · exact combined
    · exact input 1
    · exact input 2
  have packedOutput : Fits (TapeCall.wrapped (guestOutput sets S z) saved) H := by
    intro j; fin_cases j
    · exact combined
    · exact output 1
    · exact output 2
  exact ⟨raw,node,input,output,(show saved.length≤H by omega),packedInput,packedOutput⟩

end Ssc.CanonicalTask


