-- Prove2me | Definitions.hex_ad.hex_0d.Def_OnlineListLabeling_Layouts
-- name    : OnlineListLabeling_Layouts
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T19:31:54.399337+00:00
-- url     : https://prove2.me/theorems/ad0de50e-b3af-51a5-908e-e815ffd04c07
-- title:
--   Ranked layouts, relabeling cost, and history-independent couplings
-- statement:
--   A layout of $n$ ranks in $m$ slots is a strictly increasing assignment of ranks to slots. Each insertion or deletion pays one for the edited item plus the number of surviving items whose slot changes. The smaller ranks are aligned with the surviving ranks of the larger layout by skipping the edited rank. The history-independent model stores an occupancy-indexed layout law and insertion and deletion couplings for each legal rank. Agreement of the two couplings in smaller-to-larger order expresses insertion/deletion symmetry.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 3, §2 and Property 1. https://arxiv.org/pdf/2203.02763v3#page=4

import Mathlib

namespace OnlineListLabeling

/-- A sorted placement of n ranks in m slots. Fin indices are zero-based. -/
abbrev Layout (m n : ℕ) := Fin n ↪o Fin m

noncomputable instance layoutFintype (m n : ℕ) : Fintype (Layout m n) :=
  Fintype.ofFinite _

abbrev RawLayout (n : ℕ) := Fin n → ℕ

def Layout.slots {m n : ℕ} (a : Layout m n) : RawLayout n :=
  fun i => (a i).val

/-- The edit itself costs one. The old rank i survives at r.succAbove i. -/
noncomputable def editCost {n : ℕ} (r : Fin (n + 1))
    (small : RawLayout n) (large : RawLayout (n + 1)) : ℕ :=
  1 + (Finset.univ.filter fun i => small i ≠ large (r.succAbove i)).card

noncomputable def mean {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

noncomputable def expectation {α : Type} [Fintype α] (law : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (law a).toReal * f a

structure Coupling {α β : Type} (small : PMF α) (large : PMF β) where
  joint : PMF (α × β)
  fst_law : joint.map Prod.fst = small
  snd_law : joint.map Prod.snd = large

/-- Property 1. Both kinds of joint law are stored in small/large order. -/
structure HistoryIndependent (m ceiling : ℕ) where
  marginal (n : ℕ) : n ≤ ceiling → PMF (Layout m n)
  insertion (n : ℕ) (h : n + 1 ≤ ceiling) (r : Fin (n + 1)) :
    Coupling (marginal n (Nat.le_trans (Nat.le_succ n) h)) (marginal (n + 1) h)
  deletion (n : ℕ) (h : n + 1 ≤ ceiling) (r : Fin (n + 1)) :
    Coupling (marginal n (Nat.le_trans (Nat.le_succ n) h)) (marginal (n + 1) h)

def HistoryIndependent.symmetric {m ceiling : ℕ} (A : HistoryIndependent m ceiling) : Prop :=
  ∀ n h r, (A.insertion n h r).joint = (A.deletion n h r).joint

noncomputable def HistoryIndependent.insertCost {m ceiling : ℕ}
    (A : HistoryIndependent m ceiling) {n : ℕ} (h : n + 1 ≤ ceiling) (r : Fin (n + 1)) : ℝ :=
  expectation (A.insertion n h r).joint fun (a, b) => editCost r a.slots b.slots

noncomputable def HistoryIndependent.deleteCost {m ceiling : ℕ}
    (A : HistoryIndependent m ceiling) {n : ℕ} (h : n + 1 ≤ ceiling) (r : Fin (n + 1)) : ℝ :=
  expectation (A.deletion n h r).joint fun (a, b) => editCost r a.slots b.slots

noncomputable def denseCeiling (m : ℕ) (ε : ℝ) : ℕ :=
  ⌊(m : ℝ) / (1 + ε)⌋₊

noncomputable def logCost (n : ℕ) : ℝ :=
  Real.logb 2 n

noncomputable def logThreeHalves (n : ℕ) : ℝ :=
  logCost n * Real.sqrt (logCost n)

end OnlineListLabeling


