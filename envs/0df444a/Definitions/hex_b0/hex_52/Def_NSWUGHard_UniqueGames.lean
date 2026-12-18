-- Prove2me | Definitions.hex_b0.hex_52.Def_NSWUGHard_UniqueGames
-- name    : NSWUGHard_UniqueGames
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:41.852893+00:00
-- url     : https://prove2.me/theorems/b0522164-d41b-5bc9-a868-8fa3033816e1
-- title:
--   Unique games instances, labelings, bi-regularity, YES and NO cases
-- statement:
--   A unique games instance $(A\cup B,E,\Pi,[R])$ is a bipartite graph with left nodes $A$, right nodes $B$, edges $E\subseteq A\times B$, label set $[R]$ and a permutation $\pi_{a,b}$ of $[R]$ for each edge (with $\pi_{b,a}=\pi_{a,b}^{-1}$). A labeling $\Lambda:A\cup B\to[R]$ satisfies $(a,b)$ if $\pi_{a,b}(\Lambda(a))=\Lambda(b)$. The graph is left and right regular if all nodes of $A$ have a common degree $\delta_A$ and all nodes of $B$ a common degree $\delta_B$. YES case for $\delta$: some $A'\subseteq A$ with $|A'|\ge(1-\delta)|A|$ and a labeling satisfying every edge $(a,b)$ with $a\in A'$. NO case for $\delta$: every labeling satisfies fewer than $\delta|E|$ edges. Instances are encoded in binary by $|A|,|B|,R$ and, for each edge, its endpoints and the images of $\pi_{a,b}$. Labels and nodes are indexed from $0$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Section 2.4, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_24.hex_48.Def_NSWUGHard_Complexity

noncomputable section
open Classical

namespace NSWUGHard

/-- A **unique games instance** `(A ∪ B, E, Π, [R])` (arXiv:2605.27098v2, Section 2.4, p. 8):
a bipartite graph with left nodes `A = Fin nA`, right nodes `B = Fin nB`, edge set
`E ⊆ A × B`, label set `[R]` (here `Fin R`), and a permutation `π_{a,b} = perm (a, b)` of the
labels for each edge `(a, b) ∈ E`. The reverse permutation is `π_{b,a} = π_{a,b}⁻¹`, so it is not
stored; the values of `perm` off `E` are never used. -/
structure UGInstance where
  nA : ℕ
  nB : ℕ
  R : ℕ
  E : Finset (Fin nA × Fin nB)
  perm : Fin nA × Fin nB → Equiv.Perm (Fin R)

namespace UGInstance

variable (L : UGInstance)

/-- A labeling `Λ : A ∪ B → [R]`, given by its restrictions to `A` and to `B`. -/
structure Labeling where
  labA : Fin L.nA → Fin L.R
  labB : Fin L.nB → Fin L.R

/-- `Λ` satisfies the edge `(a, b)` if `π_{a,b}(Λ(a)) = Λ(b)`. -/
def Sat (Λ : L.Labeling) (e : Fin L.nA × Fin L.nB) : Prop :=
  L.perm e (Λ.labA e.1) = Λ.labB e.2

/-- The degree of a left node `a`. -/
def degA (a : Fin L.nA) : ℕ := (L.E.filter (fun e => e.1 = a)).card

/-- The degree of a right node `b` (`|Nbd(b)|`). -/
def degB (b : Fin L.nB) : ℕ := (L.E.filter (fun e => e.2 = b)).card

/-- The graph is left and right regular: all left nodes have one degree `δ_A`, all right nodes
one degree `δ_B`. -/
def IsBiregular : Prop :=
  (∃ dA : ℕ, ∀ a, L.degA a = dA) ∧ (∃ dB : ℕ, ∀ b, L.degB b = dB)

/-- YES case of Conjecture 2.1: there are `A' ⊆ A` with `|A'| ≥ (1 − δ)|A|` and a labeling
satisfying every edge `(a, b)` with `a ∈ A'`. -/
def Yes (δ : ℝ) : Prop :=
  ∃ A' : Finset (Fin L.nA), (1 - δ) * (L.nA : ℝ) ≤ (A'.card : ℝ) ∧
    ∃ Λ : L.Labeling, ∀ e ∈ L.E, e.1 ∈ A' → L.Sat Λ e

/-- NO case of Conjecture 2.1: no labeling satisfies a `δ` fraction of the edges, i.e. every
labeling satisfies fewer than `δ·|E|` edges. -/
def No (δ : ℝ) : Prop :=
  ∀ Λ : L.Labeling, ((L.E.filter (fun e => L.Sat Λ e)).card : ℝ) < δ * (L.E.card : ℝ)

/-- Binary encoding: `nA`, `nB`, `R`, then for every edge `(a, b) ∈ E` (in lexicographic order)
a marker `true`, the codes of `a` and `b` and the images `π_{a,b}(0), …, π_{a,b}(R−1)`; a final
`false`. It determines `nA, nB, R, E` and `π` on `E`. -/
def enc : List Bool :=
  encNat L.nA ++ encNat L.nB ++ encNat L.R ++
    (List.finRange L.nA).flatMap (fun a => (List.finRange L.nB).flatMap (fun b =>
      if (a, b) ∈ L.E then
        true :: (encNat (a : ℕ) ++ encNat (b : ℕ) ++
          (List.finRange L.R).flatMap (fun i => encNat ((L.perm (a, b) i : Fin L.R) : ℕ)))
      else [])) ++ [false]

end UGInstance

end NSWUGHard


