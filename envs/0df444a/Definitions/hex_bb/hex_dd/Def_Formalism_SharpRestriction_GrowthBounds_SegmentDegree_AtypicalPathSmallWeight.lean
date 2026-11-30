-- Prove2me | Definitions.hex_bb.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AtypicalPathSmallWeight
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AtypicalPathSmallWeight
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:18.79676+00:00
-- url     : https://prove2.me/theorems/bbdd5d84-0b39-5324-ab50-4a9e182742fa
-- title:
--   Atypical Path Small Weight
-- statement:
--   Definitions and structural lemmas for Atypical Path Small Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AtypicalPathSmallWeight.lean

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
def beA (n0 : ℕ) (B : Fin N → ℕ) : ℕ := ∑ i : Fin N, if i.val < n0 then B i else 0
structure IsPATHa (LL : Letters (Fin N)) (n0 : ℕ) (B : Fin N → ℕ) (μ : Fin (N + 1) → Fin (r + K) → ℤ)
    (dd : Fin N → ℕ) : Prop where
  path : ∃ P : PPath (r + K) N LL dd, P.mu = μ
  degs : ∀ i : Fin N, i.val < n0 → dd i = B i
  head : ∀ (i : Fin N) (m : Fin (r + K)), n0 ≤ i.val → m.val ≤ i.val - n0 → μ i.succ m = (beA n0 B : ℤ)
def posS {n : ℕ} (la : Fin n → ℤ) : ℤ := ∑ m, max (la m) 0
def negS {n : ℕ} (la : Fin n → ℤ) : ℤ := ∑ m, max (-la m) 0
def Xi (r K : ℕ) (bb : Fin N → ℝ) (La : ℝ) (p : ℕ) (i : Fin N) : ℝ := La * bb i / ((p : ℝ) * ((r + K : ℕ) : ℝ))
def Typ [NeZero r] (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ) (La : ℝ) (p : ℕ)
    (μ : Fin (N + 1) → Fin (r + K) → ℤ) : Prop :=
  ∀ i : Fin N,
    (LL.vec i = false → ((posS (μ i.castSucc) - posS (μ i.succ) : ℤ) : ℝ) ≤ Xi r K bb La p i) ∧
    (LL.vec i = true → r ≤ i.val → ((negS (μ i.castSucc) - negS (μ i.succ) : ℤ) : ℝ) ≤ Xi r K bb La p i) ∧
    (r ≤ i.val → (2 / 3 : ℝ) * (B (od i) : ℝ) ≤ ((plPart μ i.castSucc (lastIdx r) : ℤ) : ℝ))
def GoodA [NeZero r] (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ) (La : ℝ) (p : ℕ)
    (μ : Fin (N + 1) → Fin (r + K) → ℤ) : Prop :=
  ∀ i : Fin N, r ≤ i.val →
    (2 / 3 : ℝ) * (B (od i) : ℝ) ≤ ((plPart μ i.castSucc (lastIdx r) : ℤ) : ℝ) ∧
    (LL.vec i = true → ((∑ c, (tanPart μ i.succ c - tanPart μ i.castSucc c) : ℤ) : ℝ) ≤
      Xi r K bb La p i + 2 * (B (od i) : ℝ)) ∧
    (LL.vec i = false → ((∑ c, (plPart μ i.castSucc c - plPart μ i.succ c) : ℤ) : ℝ) ≤ Xi r K bb La p i)
def rkA (r K n0 : ℕ) (B : Fin N → ℕ) : ℕ :=
  ∏ i : Fin N, if i.val < n0 then Nat.choose (B i + (r + K) - 1) (r + K - 1) else 1
structure HypT (N n0 r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ)
    (a La : ℝ) (p : ℕ) : Prop where
  hN : N = n0 + r
  r1 : 1 ≤ r
  a3 : 3 ≤ a
  p13 : 13 ≤ p
  H1 : ∀ i : Fin N, i.val < n0 → ((r + K : ℕ) : ℝ) ≤ (B i : ℝ) ∧ (B i : ℝ) ≤ 2 * a
  H2 : ∀ i i' : Fin N, i < i' → i'.val < n0 → LL.vec i = LL.vec i' → (p : ℝ) ^ 2 / 5 * (B i : ℝ) ≤ (B i' : ℝ)
  vec_true_of_early : ∀ i : Fin N, i.val < r → LL.vec i = true
  vec_true_of_late : ∀ i : Fin N, n0 ≤ i.val + r → LL.vec i = true
  two_r_le_n0 : 2 * r ≤ n0
  N_add_r_le_K : N + r ≤ K
  H4 : ((r + K : ℕ) : ℝ) / 2 ≤ (K : ℝ) - 2 * (N : ℝ)
  N_le_a : (N : ℝ) ≤ a
  od_lt : ∀ i : Fin N, r ≤ i.val → od i < i
  od_vec : ∀ i : Fin N, r ≤ i.val → LL.vec (od i) = true
  od_card : ∀ i : Fin N, r ≤ i.val →
    (Finset.univ.filter fun l : Fin N => od i ≤ l ∧ l < i ∧ LL.vec l = true).card = r
  bb_pos : ∀ i : Fin N, r ≤ i.val → 0 < bb i
  bb_le : ∀ i l : Fin N, r ≤ i.val → l < i → l.val < n0 → (B l : ℝ) ≤ 4 * bb i / (p : ℝ)
  La_pos : 0 < La
def ell0 (N : ℕ) (a : ℝ) : ℝ := Real.log (1 + 2 * a * (N : ℝ))
abbrev QT (N r K : ℕ) := (Fin (N + 1) → Fin (r + K) → ℤ) × (ℤ → Finset (Fin K))
def SP (LL : Letters (Fin N)) (n0 : ℕ) (B : Fin N → ℕ) : Set (Fin (N + 1) → Fin (r + K) → ℤ) :=
  {μ | ∃ dd, IsPATHa LL n0 B μ dd}
def SAll (LL : Letters (Fin N)) (n0 : ℕ) (B : Fin N → ℕ) : Set (QT N r K) :=
  {q | q.1 ∈ SP LL n0 B ∧ IsSt (tanPart q.1) q.2}
def SGood [NeZero r] (LL : Letters (Fin N)) (n0 : ℕ) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ) (La : ℝ)
    (p : ℕ) : Set (QT N r K) :=
  {q | q.1 ∈ SP LL n0 B ∧ GoodA LL B od bb La p q.1 ∧ IsSt (tanPart q.1) q.2}
def PathWeightEqRank : Prop :=
  ∀ (N n0 r K : ℕ) [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ)
    (a La : ℝ) (p : ℕ), HypT N n0 r K LL B od bb a La p →
    (SAll (r := r) (K := K) LL n0 B).Finite ∧ (SAll (r := r) (K := K) LL n0 B).ncard = rkA r K n0 B
def PathCountFinite : Prop :=
  ∀ (N n0 r K : ℕ) [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ)
    (a La : ℝ) (p : ℕ), HypT N n0 r K LL B od bb a La p →
    (SP (r := r) (K := K) LL n0 B).Finite ∧
      ((SP (r := r) (K := K) LL n0 B).ncard : ℝ) ≤ Real.exp (2 * (N : ℝ) ^ 2 * ell0 N a)
def AtypicalPathSmallWeight : Prop :=
  ∀ (N n0 r K : ℕ) [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ)
    (a La : ℝ) (p : ℕ), HypT N n0 r K LL B od bb a La p →
    ∀ μ ∈ SP (r := r) (K := K) LL n0 B, ¬ Typ LL B od bb La p μ →
      (({I | IsSt (tanPart μ) I} : Set (ℤ → Finset (Fin K))).ncard : ℝ) ≤
        Real.exp (9 * (N : ℝ) ^ 2 * ell0 N a -
          min (La * ((K : ℝ) - 2 * N) / (16 * ((r + K : ℕ) : ℝ))) (((K : ℝ) - 2 * N) / 12)) * (rkA r K n0 B : ℝ)
def TypicalPathOrdersSmall : Prop :=
  ∀ (N n0 r K : ℕ) [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ)
    (a La : ℝ) (p : ℕ), HypT N n0 r K LL B od bb a La p →
    ∀ μ ∈ SP (r := r) (K := K) LL n0 B, Typ LL B od bb La p μ → GoodA LL B od bb La p μ
def LemT : Prop :=
  ∀ (N n0 r K : ℕ) [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ) (od : Fin N → Fin N) (bb : Fin N → ℝ)
    (a La : ℝ) (p : ℕ), HypT N n0 r K LL B od bb a La p →
    (SGood (r := r) (K := K) LL n0 B od bb La p).Finite ∧
      (1 - Real.exp (11 * (N : ℝ) ^ 2 * ell0 N a - min La ((r + K : ℕ) : ℝ) / 32)) * (rkA r K n0 B : ℝ) ≤
        ((SGood (r := r) (K := K) LL n0 B od bb La p).ncard : ℝ)
end Formalism.MainNotions.SelectionLemmas.Pf.T


