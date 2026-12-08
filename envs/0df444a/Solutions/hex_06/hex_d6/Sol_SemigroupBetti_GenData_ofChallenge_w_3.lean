-- Prove2me | solution 3 for SemigroupBetti.GenData.ofChallenge_w
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:06.73514+00:00
-- url     : https://prove2.me/submissions/23246e33-5be4-4bd1-98a7-ddf1f902711e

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofChallenge; first | rfl | ring | abel | norm_num | simp_all | grind)
