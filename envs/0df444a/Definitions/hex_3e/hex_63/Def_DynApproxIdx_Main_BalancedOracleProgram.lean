-- Prove2me | Definitions.hex_3e.hex_63.Def_DynApproxIdx_Main_BalancedOracleProgram
-- name    : DynApproxIdx_Main_BalancedOracleProgram
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:04:23.469541+00:00
-- url     : https://prove2.me/theorems/3e63046c-abbe-5482-a0f0-05657200a603
-- title:
--   A finite oracle RAM for balanced monotone interval decomposition
-- statement:
--   A 196-instruction program using a native binary search, descending weight buckets and a linked list of intervals for each bucket. The right-endpoint, next-pointer and pivot arrays use the left endpoint plus one as the node identifier. The zero pointer terminates each list.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 6.1, Lemma 6.1, implementation of balanced monotone range decomposition on the published oracle RAM.

import Definitions.hex_b8.hex_fd.Def_DynApproxIdx_Main_OraclePivot

namespace DynApproxIdx.Main

/-- The bucket-based balanced monotone range decomposition on the native oracle RAM. -/
def balancedOracleProgram : DynBrooks.Program :=
  [
   .read 9, .read 10, .read 11, .one 1, .one 20, .add 20 20 20, 
   .add 20 20 20, .add 20 20 20, .add 20 20 20, .add 20 20 20, .add 17 20 11, .add 17 17 1, 
   .add 18 17 10, .add 18 18 1, .add 19 18 10, .add 19 19 1, .write 1, .write 0, 
   .write 10, .read 12, .add 16 1 0, .add 26 0 1, .add 25 17 26, .store 25 10, 
   .add 25 20 12, .load 27 25, .add 25 18 26, .store 25 27, .add 25 20 12, .store 25 26, 
   -- level
   .add 25 20 12, .load 13 25, .add 25 20 12, .store 25 0, .add 14 0 0, .add 15 0 0, 
   .add 24 13 0, 
   -- count
   .sub 29 0 24, .bltz 29 40, .jmp 46, 
   -- nonempty
   .add 15 15 1, .sub 29 9 15, 
   .bltz 29 163, .add 25 18 24, .load 24 25, .jmp 37, 
   -- grow
   .sub 29 9 15, .bltz 29 163, 
   .sub 29 0 13, .bltz 29 51, .jmp 106, 
   -- take
   .add 24 13 0, .add 25 18 24, .load 13 25, 
   .sub 2 24 1, .add 25 17 24, .load 21 25, .add 3 24 0, .add 4 21 0, .add 5 12 0, 
   -- pivot
   .sub 7 3 4, .bltz 7 63, .jmp 75, .add 6 3 4, .shr 6 6 1, .write 1, 
   .write 2, .write 6, .read 8, .sub 7 8 5, .bltz 7 73, .add 4 6 0, 
   .jmp 60, .add 3 6 1, .jmp 60, 
   -- afterPivot
   .sub 29 3 21, .bltz 29 78, .jmp 100, 
   -- maybe
   .write 1, .write 3, .write 21, .read 22, .sub 29 22 12, .bltz 29 100, 
   .add 25 17 24, .store 25 3, .add 25 19 24, .store 25 3, .add 25 18 24, .store 25 14, 
   .add 14 24 0, .add 23 3 1, .add 25 17 23, .store 25 21, .add 25 18 23, .store 25 13, 
   .add 13 23 0, .add 15 15 1, .add 16 16 1, .jmp 46, 
   -- stable
   .add 25 19 24, .store 25 3, 
   .add 25 18 24, .store 25 14, .add 14 24 0, .jmp 46, 
   -- lower
   .sub 29 0 14, .bltz 29 110, 
   .sub 12 12 1, .jmp 30, 
   -- item
   .add 24 14 0, .add 25 18 24, .load 14 25, .sub 2 24 1, 
   .add 25 17 24, .load 21 25, .add 25 19 24, .load 3 25, .sub 4 3 1, .sub 29 2 4, 
   .bltz 29 122, .jmp 136, 
   -- prefix
   .write 1, .write 2, .write 4, .read 22, 
   .add 26 2 1, .add 25 17 26, .store 25 4, .add 25 20 22, .load 27 25, .add 25 18 26, 
   .store 25 27, .add 25 20 22, .store 25 26, .add 16 16 1, 
   -- single
   .add 26 4 1, .add 25 17 26, 
   .store 25 3, .add 25 20 0, .load 27 25, .add 25 18 26, .store 25 27, .add 25 20 0, 
   .store 25 26, .sub 29 3 21, .bltz 29 148, .jmp 106, 
   -- suffix
   .write 1, .write 3, 
   .write 21, .read 22, .add 26 3 1, .add 25 17 26, .store 25 21, .add 25 20 22, 
   .load 27 25, .add 25 18 26, .store 25 27, .add 25 20 22, .store 25 26, .add 16 16 1, 
   .jmp 106, 
   -- output
   .add 22 12 0, .write 0, .write 16, 
   -- outHeld
   .sub 29 0 14, .bltz 29 169, 
   .jmp 177, 
   -- printHeld
   .sub 2 14 1, .add 25 17 14, .load 21 25, .write 2, .write 21, 
   .add 25 18 14, .load 14 25, .jmp 166, 
   -- outTodo
   .sub 29 0 13, .bltz 29 182, .sub 29 0 12, 
   .bltz 29 190, .jmp 194, 
   -- printTodo
   .sub 2 13 1, .add 25 17 13, .load 21 25, .write 2, 
   .write 21, .add 25 18 13, .load 13 25, .jmp 177, 
   -- outLevel
   .sub 12 12 1, .add 25 20 12, 
   .load 13 25, .jmp 177, 
   -- outEnd
   .write 22, .halt]

/-- The nonzero head of each interval is its left endpoint plus one. The two arrays
store the right endpoint and next link. The null pointer denotes the empty list. -/
inductive BucketChain (M : ℕ → ℕ) (R N m : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | nil : BucketChain M R N m 0 []
  | cons {l r : ℕ} {xs : List (ℕ × ℕ)} (lt : l < r) (le : r ≤ m)
      (endpoint : M (R+(l+1))=r) (tail : BucketChain M R N m (M (N+(l+1))) xs) :
      BucketChain M R N m (l+1) ((l,r)::xs)

/-- Contents of the buckets below the current weight, in descending order. -/
def descendingBuckets (F : ℕ → List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | v+1 => F v ++ descendingBuckets F v

end DynApproxIdx.Main


