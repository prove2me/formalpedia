-- Prove2me | solution 1 for LangtonsAnt.moveBy_lin
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:30.586423+00:00
-- url     : https://prove2.me/submissions/a619dbc3-d04b-49d3-a9ae-44ec93376fae

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
import Theorems.hex_82.hex_2b.Thm_LangtonsAnt_addAt_length
import Theorems.hex_d4.hex_9b.Thm_LangtonsAnt_lin_addAt
import Theorems.hex_e8.hex_f4.Thm_LangtonsAnt_lin_replicate

/-
Boxes, and a checker for coverings of a box
(`proofs/langtons_ant/three_black_cells_covering.md`, Sections 3.2 and 5).

The families of `CoverFamilies.lean` have two black cells and two parameters, and their coverings
have the form of `proofs/langtons_ant/two_black_cells.md`, Section 6.3. Here a family has any number
of cells and of parameters, and a covering may use every guard that the stack checker accepts:
opposite stretches, stretches by several periods, crossings in blocks of any length.

* A *box* is a list of cells, each with a vector for every parameter: `boxAt B ν` is the list of
  the cells `z + Σ ν j · v j`. Every parameter runs through all natural numbers. A lower bound, a
  fixed value and a progression are substitutions `a + b n` for a parameter `n` (`boxSub`), and
  they give a box again (`boxSub_at`).
* A *certificate* is a list of integers, which comes from outside and is not trusted. It is a
  tree, written in prefix form:

      0 f                       the box does not depend on its parameters, and `findSparse` finds
                                the highway of its state within `f` blocks;
      1 line uses               a line of the stack checker, as numbers (below), that the checker
                                accepts, and for every stretch of the line three numbers `j m q`:
                                the box is the family of the line in which that stretch is applied
                                `m + q n` times, where `n` is the parameter `j` of the box;
      2 j δ c₀ … c_{δ-1} c      certificates for the boxes with the parameter `j` equal to
                                `0, …, δ - 1`, and one for the box with the parameter `j` at least `δ`;
      3 j p c₀ … c_{p-1}        certificates for the boxes in which the parameter `j` is `r + p n`,
                                for every `r < p`.

  A line is `kind ns stretches ncells cells final drift nrules rules`, with the numbers of a line
  `CERT` (`kind` 0), `CERTQ` (1) or `CERTP` (2) of the program `stackcheck` in their order.
* `coverBox_sound`: if `coverBox` accepts a certificate for a box, every member of the box reaches
  the highway. `coverTree_sound` is the same with the lines apart: `coverTree` tests the tree and
  returns the lines of its leaves, and the theorem has the answers of the checker for these lines
  as a hypothesis.

What the functions read is not trusted and need not be: the theorem holds whatever the list is.
The test of a leaf compares the box with the family of the line as Lean computes it from the
stretches and the cells of the line (`lineBox`, `lineBox_at`), so that nothing rests on how the
caller understands a line.
-/

namespace LangtonsAnt

/-! ### Sums of cells -/

private theorem bx_nsmul_add (a b : Nat) (w : Cell) :
    Cell.nsmul (a + b) w = Cell.nsmul a w + Cell.nsmul b w := by
  apply Cell.ext
  · show ((a + b : Nat) : Int) * w.x = (a : Int) * w.x + (b : Int) * w.x
    rw [Int.natCast_add, Int.add_mul]
  · show ((a + b : Nat) : Int) * w.y = (a : Int) * w.y + (b : Int) * w.y
    rw [Int.natCast_add, Int.add_mul]

private theorem bx_nsmul_nsmul (a b : Nat) (w : Cell) :
    Cell.nsmul a (Cell.nsmul b w) = Cell.nsmul (a * b) w := by
  apply Cell.ext
  · show (a : Int) * ((b : Int) * w.x) = ((a * b : Nat) : Int) * w.x
    rw [Int.natCast_mul, Int.mul_assoc]
  · show (a : Int) * ((b : Int) * w.y) = ((a * b : Nat) : Int) * w.y
    rw [Int.natCast_mul, Int.mul_assoc]

private theorem bx_add_zero (a : Cell) : a + ⟨0, 0⟩ = a := by
  apply Cell.ext <;> simp

/-! ### Boxes -/

/-! ### Substitutions -/

/-! ### A box without parameters -/

/-! ### The family of a line, as a box -/

theorem lvec_length (k : Nat) (us : List Use) : ∀ (cs : List Spec) (z : Cell), (lvec k us cs z).length = k
  | [], _ => List.length_replicate
  | a :: cs, z => by
    have ih := lvec_length k us cs z
    by_cases h : a.d.lev z < a.s
    · have e : lvec k us (a :: cs) z = lvec k us cs z := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_pos h]
      rw [e]; exact ih
    · have e : lvec k us (a :: cs) z =
          addAt (Cell.nsmul (useMul us a.id) a.d.vec) (usePar us a.id) (lvec k us cs z) := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_neg h]
      rw [e, addAt_length]; exact ih

/-! ### Lines -/

/-! ### Reading a line

Nothing is proved about these functions, and nothing has to be. They are as strict as the program
`stackcheck` is. -/

/-! ### The pieces of a certificate

A function that reads a certificate returns the rest of the list and the lines of the leaves that
it has read. It does not ask the checker about these lines: the theorems below have the answers
of the checker as a hypothesis, and `coverBox` asks for them at the end. So a caller that has many
boxes with the same lines can ask the checker once for every line. -/

/-! ### Coverings -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (k : Nat) (us : List Use) (ν : Nat → Nat) :
    ∀ (cs : List Spec), usesOk k us cs = true → ∀ z,
      moveBy (useNu us ν) cs z = lbase us cs z + lin ν 0 (lvec k us cs z)
| [], _, z => by
    show z = z + lin ν 0 (List.replicate k ⟨0, 0⟩)
    rw [lin_replicate, bx_add_zero]
  | a :: cs, h, z => by
    unfold usesOk at h
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := solution k us ν cs h.2 z
    have hk : usePar us a.id < k := of_decide_eq_true h.1
    by_cases hl : a.d.lev z < a.s
    · have e1 : moveBy (useNu us ν) (a :: cs) z = moveBy (useNu us ν) cs z := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_pos hl]
      have e2 : lbase us (a :: cs) z = lbase us cs z := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_pos hl]
      have e3 : lvec k us (a :: cs) z = lvec k us cs z := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_pos hl]
      rw [e1, e2, e3]
      exact ih
    · have e1 : moveBy (useNu us ν) (a :: cs) z =
          moveBy (useNu us ν) cs z + Cell.nsmul (useNu us ν a.id) a.d.vec := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_neg hl]
      have e2 : lbase us (a :: cs) z = lbase us cs z + Cell.nsmul (useOff us a.id) a.d.vec := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_neg hl]
      have e3 : lvec k us (a :: cs) z =
          addAt (Cell.nsmul (useMul us a.id) a.d.vec) (usePar us a.id) (lvec k us cs z) := by
        show (if a.d.lev z < a.s then _ else _) = _
        rw [if_neg hl]
      have e4 : useNu us ν a.id = useOff us a.id + useMul us a.id * ν (usePar us a.id) := rfl
      have hlen : usePar us a.id < (lvec k us cs z).length := by
        rw [lvec_length]; exact hk
      rw [e1, e2, e3, e4, ih, lin_addAt ν _ _ _ 0 hlen, bx_nsmul_add, bx_nsmul_nsmul, Nat.zero_add,
        Nat.mul_comm (ν (usePar us a.id))]
      apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
