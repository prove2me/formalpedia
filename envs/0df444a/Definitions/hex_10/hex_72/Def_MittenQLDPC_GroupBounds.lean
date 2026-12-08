-- Prove2me | Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds
-- name    : MittenQLDPC_GroupBounds
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:25.393834+00:00
-- url     : https://prove2.me/theorems/1072b0dd-6683-551f-9616-51c5f0a00901
-- title:
--   Commutator subgroup sum $\sigma$, weight matrix $W(A)$, row and column sums
-- statement:
--   `commSum G` $=\sigma=\sum_{k\in[G,G]}k\in\mathbb F_2[G]$ (G14). `weightMat A i j` $=W(A)_{ij}$, the number of group elements with coefficient $1$ in $A_{ij}$ (G19); `rowSum A i` $=R_i(A)$, `colSum A j` $=C_j(A)$ (Definition 26). The order of Definition 24 is Mathlib's `orderOf`; the lifted classical code $A_L=L(A)$ (G15) has distance `dL A`.
-- source:
--   arXiv:2607.28795v2, Definitions 23-26, (G14)-(G15), (G19), (G28), pp. 64-68

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix

noncomputable section

/-!
# Commutator subgroup sum, weight matrix and row/column sums (Definitions 23, 25, 26)

Bhardwaj et al., arXiv:2607.28795v2, Appendix G.2-G.4, (G14)-(G15) (p. 64), Definition 24 (p. 65),
Definitions 25-26, (G19), (G28) (pp. 66, 68).

* `commSum G = σ = Σ_{k ∈ [G,G]} k ∈ F₂[G]` (G14); `[G,G]` is Mathlib's `commutator G`.
* The order `ord(g)` of Definition 24 is Mathlib's `orderOf g` (finite groups only occur).
* `weightMat A i j = W(A)_{ij} = #{g : coefficient of g in A_{ij} is 1}` (G19), via the published
  `ZSZLPCodes.wt`; `rowSum A i = R_i(A) = Σ_j W_{ij}`, `colSum A j = C_j(A) = Σ_i W_{ij}` (Def. 26).
* The classical code of `A` is `A_L = L(A)` (G15) with distance `dL A` (`d_{A_L}`).
-/

namespace MittenQLDPC

open ZSZLPCodes

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

open Classical in
/-- `σ = Σ_{k ∈ K} k ∈ F₂[G]` for the commutator subgroup `K = [G, G]` (G14). -/
def commSum (G : Type*) [Group G] [Fintype G] : GA G :=
  ∑ k ∈ Finset.univ.filter (fun g : G => g ∈ commutator G), gOf k

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The weight matrix `W(A)_{ij}` = number of group elements with coefficient `1` in `A_{ij}` (G19). -/
def weightMat (A : Matrix m n (GA G)) : Matrix m n ℕ := fun i j => wt (A i j)

/-- Row sum `R_i(A) = Σ_j W(A)_{ij}` (Definition 26). -/
def rowSum (A : Matrix m n (GA G)) (i : m) : ℕ := ∑ j, weightMat A i j

/-- Column sum `C_j(A) = Σ_i W(A)_{ij}` (Definition 26). -/
def colSum (A : Matrix m n (GA G)) (j : n) : ℕ := ∑ i, weightMat A i j

end MittenQLDPC


