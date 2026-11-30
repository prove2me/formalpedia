-- Prove2me | solution 1 for LefebvreVariations.perfect_code_quaternary_length_five
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:48:34.771832+00:00
-- url     : https://prove2.me/submissions/b33fc7cd-e935-4978-b3dd-a702aecdcda9

import Mathlib

/-- multiplication and addition tables of GF(4) = {0, 1, ω, ω²} -/
def gmul : Fin 4 → Fin 4 → Fin 4 := ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]]
def gadd : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
/-- generator matrix of the [5,3] Hamming code over GF(4) -/
def gen : Fin 3 → Fin 5 → Fin 4 := ![![1, 1, 1, 0, 0], ![2, 1, 0, 1, 0], ![3, 1, 0, 0, 1]]

def enc (m : Fin 3 → Fin 4) : Fin 5 → Fin 4 :=
  fun j => gadd (gadd (gmul (m 0) (gen 0 j)) (gmul (m 1) (gen 1 j))) (gmul (m 2) (gen 2 j))

set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ (C : Finset (Fin 5 → Fin 4)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ ∑ i, if x i ≠ y i then 1 else 0) ∧
      (Finset.univ (α := Fin 5 → Fin 4)).card ≤ C.card * (1 + 5 * (4 - 1)) :=
  ⟨Finset.univ.image enc, by decide +kernel, by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have : (Finset.univ.image enc).card = 64 := by decide +kernel
    rw [this]; norm_num⟩
