-- Prove2me | Definitions.hex_81.hex_4f.Def_AutobidInapprox_Extension
-- name    : AutobidInapprox_Extension
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:37.085621+00:00
-- url     : https://prove2.me/theorems/814f0220-d015-557a-8c9a-9f9c16f5c254
-- title:
--   Conservative extensions (Lemma 3.7) and the input set [1, 1+ε] ∪ {M}
-- statement:
--   Autobidder $i$ *can win* item $j$ under $m$ if it has a highest bid on $j$ and its bid is at least its reserve $\rho_{ij}$. Autobidders $A$ *never win* items $B$ if no $i\in A$ can win any $j\in B$ for any $m\in[1,M]^N$.
--
--   $I'=(N',S',\cdot)$ is a **conservative extension** of $I=(N,S,\cdot)$ along embeddings $N\hookrightarrow N'$, $S\hookrightarrow S'$ if: $I'$ agrees with $I$ on original autobidders and items (values, item reserves, signals) and has the same $M$; original autobidders never win new items; new autobidders never win original items; and every original autobidder faces the same price on every original item before and after extension. The last clause is not printed in the paper and is needed for Lemma 3.7; zero value for new autobidders on original items, as in the paper's gadgets, is sufficient but not necessary.
--
--   $\mathrm{LowOrHigh}(\varepsilon,M,m)$ means $m\in[1,1+\varepsilon]\cup\{M\}$.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 3.7 and the sentence after it, p. 13 (PDF 15); Lemmas 3.8-3.9, pp. 13-14 (PDF 15-16)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

namespace Instance

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

/-- Under the multipliers `m`, autobidder `i` can obtain a positive fraction of item `j`: it has a
highest bid on `j` and its bid clears the reserve price it faces (Item 1 of Definition 2.1, with
the reserve prices of Remark 2.2 and Definition 3.16). -/
def CanWin (m : N → ℝ) (i : N) (j : S) : Prop :=
  I.IsTopBid m i j ∧ I.effReserve i j ≤ I.bid m i j

/-- The autobidders in `A` never obtain a positive fraction of an item in `B`, no matter the choice
of multipliers in `[1, M]` (arXiv:2602.09110v1, Lemma 3.7, p. 13). -/
def NeverWins (A : Set N) (B : Set S) : Prop :=
  ∀ m : N → ℝ, (∀ i, 1 ≤ m i ∧ m i ≤ I.M) → ∀ i ∈ A, ∀ j ∈ B, ¬ I.CanWin m i j

end Instance

/-- `I' = (N', S', ·)` is a **conservative extension** of `I = (N, S, ·)` (arXiv:2602.09110v1,
Lemma 3.7 and the sentence after it, p. 13), with `N ⊂ N'` and `S ⊂ S'` given by the embeddings
`eN`, `eS`:
* `I'` agrees with `I` on the original autobidders and items (values, item reserve prices, signals)
  and has the same multiplier bound `M`;
* every original autobidder never obtains a positive fraction of a new item, and every new
  autobidder never obtains a positive fraction of an original item, no matter the multipliers
  in `[1, M]` (the preconditions of Lemma 3.7);
* new autobidders do not change the price paid by any original autobidder on an original item.
  This clause is not printed in the paper and is needed for Lemma 3.7: a new autobidder can set an
  original item's second price without ever winning that item.  Zero value on original items, as
  in all of the paper's gadgets, is a sufficient but not necessary way to ensure this clause. -/
structure IsConservativeExt {N S N' S' : Type} [Fintype N] [Fintype S] [Fintype N'] [Fintype S']
    (I : Instance N S) (I' : Instance N' S') (eN : N ↪ N') (eS : S ↪ S') : Prop where
  val_eq : ∀ i j, I'.val (eN i) (eS j) = I.val i j
  M_eq : I'.M = I.M
  reserve_eq : ∀ j, I'.reserve (eS j) = I.reserve j
  signal_eq : ∀ i j, I'.signal (eN i) (eS j) = I.signal i j
  old_never_new : I'.NeverWins (Set.range eN) (Set.range eS)ᶜ
  new_never_old : I'.NeverWins (Set.range eN)ᶜ (Set.range eS)
  old_price_eq : ∀ (m : N' → ℝ) i j,
    I'.price m (eN i) (eS j) = I.price (fun i' => m (eN i')) i j

/-- The admissible input multipliers of the NAND and NOT gadgets (Lemmas 3.8, 3.9, C.1, C.2):
`m ∈ [1, 1 + ε] ∪ {M}`. -/
def LowOrHigh (ε M m : ℝ) : Prop := (1 ≤ m ∧ m ≤ 1 + ε) ∨ m = M

end AutobidInapprox


