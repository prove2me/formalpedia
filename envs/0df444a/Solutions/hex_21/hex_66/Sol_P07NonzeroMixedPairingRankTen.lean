-- Prove2me | solution 1 for P07NonzeroMixedPairingRankTen
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T15:36:45.928838+00:00
-- url     : https://prove2.me/submissions/db6bea85-3bb3-4bb5-ad78-f3e94d77b8c7

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FourForm.NonzeroMixed

private def ab : Fin 4 → Fin 4 → Pair :=
  ![![⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 6}, by decide⟩, ⟨{0, 7}, by decide⟩],
    ![⟨{1, 4}, by decide⟩, ⟨{1, 5}, by decide⟩, ⟨{1, 6}, by decide⟩, ⟨{1, 7}, by decide⟩],
    ![⟨{2, 4}, by decide⟩, ⟨{2, 5}, by decide⟩, ⟨{2, 6}, by decide⟩, ⟨{2, 7}, by decide⟩],
    ![⟨{3, 4}, by decide⟩, ⟨{3, 5}, by decide⟩, ⟨{3, 6}, by decide⟩, ⟨{3, 7}, by decide⟩]]

private def chooseTwo : Fin 6 → Fin 2 → Fin 4 :=
  ![![0, 1], ![0, 2], ![0, 3], ![1, 2], ![1, 3], ![2, 3]]

private def target (a b : Fin 6) : Finset (Fin 8) :=
  (ab (chooseTwo a 0) (chooseTwo b 0)).1 ∪
  (ab (chooseTwo a 1) (chooseTwo b 1)).1

private def rows (a b : Fin 6) : Fin 10 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩,
    ab (chooseTwo a 0) (chooseTwo b 0), ab (chooseTwo a 0) (chooseTwo b 1),
    ab (chooseTwo a 1) (chooseTwo b 0), ab (chooseTwo a 1) (chooseTwo b 1)]

private def cols (a b : Fin 6) : Fin 10 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩,
    ab (chooseTwo a 1) (chooseTwo b 1), ab (chooseTwo a 1) (chooseTwo b 0),
    ab (chooseTwo a 0) (chooseTwo b 1), ab (chooseTwo a 0) (chooseTwo b 0)]

/-- In the normalized four-plus-four case, any nonzero `(2,2)` coefficient
    forces the four-form pairing to have rank at least ten. -/
theorem rank_at_least_ten_of_two_two
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (s : Finset (Fin 8)) (hs : s.card = 4)
    (hs2 : (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2)
    (hg : g s = 1) :
    10 ≤ (pairing g).rank := by
  classical
  have cover : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2 →
      ∃ a b : Fin 6, target a b = s := by decide
  rcases cover s hs hs2 with ⟨a, b, he⟩
  have htarget : g (target a b) = 1 := by simpa [he] using hg
  have shape : ∀ i j : Fin 10,
      let x := (rows a b i).1
      let y := (cols a b j).1
      if i = j then
        Disjoint x y ∧ (x ∪ y = {0, 1, 2, 3} ∨ x ∪ y = target a b)
      else
        ¬Disjoint x y ∨
          (Disjoint x y ∧ (x ∪ y).card = 4 ∧
            ((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3) := by
    fin_cases a <;> fin_cases b <;> decide
  have hsub : (pairing g).submatrix (rows a b) (cols a b) =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 2)) := by
    ext i j
    by_cases hij : i = j
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      rcases hh with ⟨hd, hcase⟩
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing, hd]
      rcases hcase with hcase | hcase
      · simpa only [hcase] using hA
      · simpa only [hcase] using htarget
    · have hh := shape i j
      simp only [hij, ↓reduceIte] at hh
      simp only [Matrix.submatrix_apply, Matrix.one_apply, hij, ↓reduceIte, pairing]
      rcases hh with hn | ⟨hd, hc, hcount⟩
      · simp [hn]
      · simp only [hd, ↓reduceIte]
        exact h3 _ hc hcount
  have h := Matrix.rank_submatrix_le (pairing g) (rows a b) (cols a b)
  rw [hsub, Matrix.rank_one] at h
  simpa using h


end P07FourForm.NonzeroMixed

theorem solution (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (s : Finset (Fin 8)) (hs : s.card = 4)
    (hs2 : (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 2)
    (hg : g s = 1) :
    10 ≤ (P07FourForm.pairing g).rank :=
  P07FourForm.NonzeroMixed.rank_at_least_ten_of_two_two g hA h3 s hs hs2 hg

#print axioms solution
