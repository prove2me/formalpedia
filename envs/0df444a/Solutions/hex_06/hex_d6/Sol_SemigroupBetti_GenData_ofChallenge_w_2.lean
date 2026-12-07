-- Prove2me | solution 2 for SemigroupBetti.GenData.ofChallenge_w
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:17.598641+00:00
-- url     : https://prove2.me/submissions/9ffdebc4-e09f-4714-9b15-a8d54310116a

module
public import Definitions.hex_c1.hex_e5.Def_SemigroupBetti_Fiber
public import Definitions.hex_2e.hex_f2.Def_SemigroupBetti_Bridge
set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset MvPolynomial
open SemigroupBetti.GenData
variable (n : Fin 4 → ℕ) (hpos : 0 < n 0) (hmono : StrictMono n)
  (hgcd : Finset.univ.gcd n = 1)
  (hmin : ∀ i : Fin 4, n i ∉ AddSubmonoid.closure (n '' {j | j ≠ i}))
theorem solution : (ofChallenge n hpos hmono hgcd hmin).w = n 3 - n 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
