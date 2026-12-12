-- Prove2me | Definitions.hex_9f.hex_26.Def_MTightCornerDensityChoiceFamily
-- name    : MTightCornerDensityChoiceFamily
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:29:37.054207+00:00
-- url     : https://prove2.me/theorems/9f2608ff-fca4-5d0a-8ad9-46f0368b0fa5
-- title:
--   Matroid prophet module Submission.TightCorner.DensityChoiceFamily
-- statement:
--   Module `Submission.TightCorner.DensityChoiceFamily` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/DensityChoiceFamily.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_ff.hex_4f.Def_MTightCornerDensityPathIndependent
import Definitions.hex_9a.hex_89.Def_MTightCornerCertificateCounting

/-!
# Arbitrary spanning certificates as independent density generators

Lane D1. `CertificateCounting.mem_spanFinset` says that every member `S` of
`spanFinset M R Q D (r(Q) - r(R))` (with `Q = densityExpansion M hE κ D P`)
satisfies `↑S ⊆ D ∩ (Q \ R)`, `S.card = r(Q) - r(R)` and
`M.closure (R ∪ ↑S) = Q`.  This file upgrades *every* such arbitrary choice
`S` (not just the one picked by `densityExpansion_independent_generator_step`)
to an independent generator batch over a given basis `B` of `R`, with the same
density cost bound.  The globalisation assembles, for a monotone density path
`P` and horizon `N`, the full pi-family of choices over `Fin (N+1)` together
with one fixed basis family `B`, and counts it below by
`κ ^ (Σ_{j ≤ N} d_j)` using `densityExpansion_spanning_count`.
-/

namespace TightCorner

open Set OAI.MatroidProphet

variable {α : Type*} [Fintype α]

/-- Parametric step lemma: for a flat `R` with `P ⊆ R ⊆ Q := densityExpansion M hE κ D P`,
a given basis `B` of `R`, and an *arbitrary* certificate
`S ∈ spanFinset M R Q D (natRank M Q - natRank M R)`, the set `B ∪ ↑S` is
independent, spans `Q`, the batch `↑S` lies in the slice
`(D ∩ Q) \ M.closure R`, and the density cost inequality holds:
`κ * S.card + (D ∩ R).ncard ≤ (D ∩ Q).ncard`.

Independence: `B` and `↑S` are disjoint (`B ⊆ R`, `↑S ⊆ Q \ R`), so
`|B ∪ ↑S| = |B| + |S| = r(R) + (r(Q) - r(R)) = r(Q)`.  A basis `B'` of
`B ∪ ↑S` has `|B'| = r(B ∪ S) = r(closure (B ∪ S)) = r(Q) = |B ∪ S|` and
`B' ⊆ B ∪ S`, hence `B' = B ∪ S`, so `B ∪ S` is independent.  Spanning uses
`M.closure_union_closure_left_eq` and `M.closure B = M.closure R`. -/
theorem densityExpansion_any_generator_step
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D P R : Set α) (hR : M.IsFlat R)
    (hPR : P ⊆ R) (hRQ : R ⊆ densityExpansion M hE κ D P)
    (B : Set α) (hB : M.IsBasis B R) (S : Finset α)
    (hS : S ∈ spanFinset M R (densityExpansion M hE κ D P) D
      (natRank M (densityExpansion M hE κ D P) - natRank M R)) :
    M.Indep (B ∪ ↑S) ∧
    M.closure (B ∪ ↑S) = densityExpansion M hE κ D P ∧
    ↑S ⊆ (D ∩ densityExpansion M hE κ D P) \ M.closure R ∧
    κ * S.card + (D ∩ R).ncard ≤
      (D ∩ densityExpansion M hE κ D P).ncard := by
  classical
  set Q := densityExpansion M hE κ D P with hQdef
  have hQflat : M.IsFlat Q := densityExpansion_flat M hE κ D P
  have hQ : IsDensityMax M κ D P Q := (densityExpansion_spec M hE κ D P).1
  obtain ⟨hSsub, hScard, hSspan⟩ := mem_spanFinset.mp hS
  have hrle : natRank M R ≤ natRank M Q := natRank_mono M hRQ
  -- `B` and `↑S` are disjoint: `B ⊆ R` and `↑S ⊆ Q \ R`.
  have hdisj : Disjoint B (↑S : Set α) := by
    rw [Set.disjoint_left]
    intro x hxB hxS
    exact (hSsub hxS).2.2 (hB.subset hxB)
  -- Cardinality of `B ∪ ↑S` is `r(Q)`.
  have hcardBS : (B ∪ ↑S).ncard = natRank M Q := by
    rw [Set.ncard_union_eq hdisj, Set.ncard_coe_finset, hScard,
      ← natRank_eq_ncard_of_basis M hB]
    omega
  -- `B ∪ ↑S` spans `Q`: replace `B` by `R` inside the closure.
  have hclosure : M.closure (B ∪ ↑S) = Q := by
    calc M.closure (B ∪ ↑S)
        = M.closure (M.closure B ∪ ↑S) :=
          (M.closure_union_closure_left_eq B ↑S).symm
      _ = M.closure (M.closure R ∪ ↑S) := by rw [hB.closure_eq_closure]
      _ = M.closure (R ∪ ↑S) := M.closure_union_closure_left_eq R ↑S
      _ = Q := hSspan
  -- Independence: a basis of `B ∪ ↑S` inside it has the same cardinality.
  have hInd : M.Indep (B ∪ ↑S) := by
    have hsubE : B ∪ (↑S : Set α) ⊆ M.E := by
      apply union_subset hB.left_subset_ground
      intro x hx
      exact hQflat.subset_ground (hSsub hx).2.1
    obtain ⟨B', hB'⟩ := M.exists_isBasis (B ∪ ↑S) hsubE
    have hB'card : B'.ncard = natRank M Q := by
      have h1 : natRank M (B ∪ ↑S) = B'.ncard := natRank_eq_ncard_of_basis M hB'
      have h2 : natRank M Q = natRank M (B ∪ ↑S) := by
        rw [← hclosure, natRank_closure]
      omega
    have heq : B' = B ∪ ↑S :=
      Set.eq_of_subset_of_ncard_le hB'.subset (by rw [hB'card, hcardBS])
    rw [← heq]
    exact hB'.indep
  -- The batch lies in the slice over `R` (using `M.closure R = R`).
  have hslice : (↑S : Set α) ⊆ (D ∩ Q) \ M.closure R := by
    intro x hx
    have hx' := hSsub hx
    refine ⟨⟨hx'.1, hx'.2.1⟩, ?_⟩
    rw [hR.closure]
    exact hx'.2.2
  -- Density cost: competitor inequality at `R` against the maximiser `Q`.
  have hcost : κ * S.card + (D ∩ R).ncard ≤ (D ∩ Q).ncard := by
    have hm := hQ.2.2 R hR hPR
    dsimp [densityObjective] at hm
    have hmul : κ * S.card + κ * natRank M R = κ * natRank M Q := by
      rw [hScard, ← Nat.mul_add, Nat.sub_add_cancel hrle]
    exact_mod_cast (show (κ : ℤ) * S.card + (D ∩ R).ncard ≤ (D ∩ Q).ncard by
      have hmul' : (κ : ℤ) * S.card + (κ : ℤ) * natRank M R =
          (κ : ℤ) * natRank M Q := by exact_mod_cast hmul
      omega)
  exact ⟨hInd, hclosure, hslice, hcost⟩

/-- Existential-basis flavour of `densityExpansion_any_generator_step`: for every
certificate `S` there is a basis `B` of `R` such that `B ∪ ↑S` is an independent
set spanning the density expansion, with the slice and cost conclusions. -/
theorem densityExpansion_any_generator_step_exists
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D P R : Set α) (hR : M.IsFlat R)
    (hPR : P ⊆ R) (hRQ : R ⊆ densityExpansion M hE κ D P)
    (S : Finset α)
    (hS : S ∈ spanFinset M R (densityExpansion M hE κ D P) D
      (natRank M (densityExpansion M hE κ D P) - natRank M R)) :
    ∃ B : Set α,
      M.IsBasis B R ∧ M.Indep (B ∪ ↑S) ∧
      M.closure (B ∪ ↑S) = densityExpansion M hE κ D P ∧
      ↑S ⊆ (D ∩ densityExpansion M hE κ D P) \ M.closure R ∧
      κ * S.card + (D ∩ R).ncard ≤
        (D ∩ densityExpansion M hE κ D P).ncard := by
  obtain ⟨B, hB⟩ := M.exists_isBasis R hR.subset_ground
  obtain ⟨hInd, hclosure, hslice, hcost⟩ :=
    densityExpansion_any_generator_step M hE κ hκ D P R hR hPR hRQ B hB S hS
  exact ⟨B, hB, hInd, hclosure, hslice, hcost⟩

/-- Facts about each prior flat `densityPathPriorFlat M hE κ D P j` along a
monotone path `P`: it is a flat containing `P j` and contained in the density
expansion at `P j`.  (Same computation as in
`densityPath_independent_generator_step`.) -/
theorem densityPathPriorFlat_facts
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D : Set α) (P : ℕ → Set α)
    (hP : Monotone P) (j : ℕ) :
    M.IsFlat (densityPathPriorFlat M hE κ D P j) ∧
    P j ⊆ densityPathPriorFlat M hE κ D P j ∧
    densityPathPriorFlat M hE κ D P j ⊆ densityExpansion M hE κ D (P j) := by
  classical
  by_cases hj : j = 0
  · subst j
    refine ⟨?_, ?_, ?_⟩
    · simpa [densityPathPriorFlat] using
        (Matroid.isFlat_closure (M := M) (P 0))
    · have h : P 0 ⊆ M.closure (P 0) := M.subset_closure (P 0) (by simp [hE])
      simpa [densityPathPriorFlat] using h
    · have h : M.closure (P 0) ⊆ densityExpansion M hE κ D (P 0) :=
        (M.closure_subset_closure
          (densityExpansion_extensive M hE κ D (P 0))).trans_eq
          (densityExpansion_flat M hE κ D (P 0)).closure
      simpa [densityPathPriorFlat] using h
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    have hprev : j - 1 + 1 = j := by omega
    have hQQ : densityExpansion M hE κ D (P (j - 1)) ⊆
        densityExpansion M hE κ D (P j) := by
      apply densityExpansion_mono
      rw [← hprev]
      exact hP (Nat.le_succ _)
    refine ⟨?_, ?_, ?_⟩
    · simpa [densityPathPriorFlat, hj] using
        (Matroid.isFlat_closure (M := M)
          (P j ∪ densityExpansion M hE κ D (P (j - 1))))
    · have h : P j ⊆ M.closure (P j ∪ densityExpansion M hE κ D (P (j - 1))) :=
        subset_union_left.trans (M.subset_closure _ (by simp [hE]))
      simpa [densityPathPriorFlat, hj] using h
    · have h : M.closure (P j ∪ densityExpansion M hE κ D (P (j - 1))) ⊆
          densityExpansion M hE κ D (P j) :=
        (M.closure_subset_closure (union_subset
          (densityExpansion_extensive M hE κ D (P j)) hQQ)).trans_eq
          (densityExpansion_flat M hE κ D (P j)).closure
      simpa [densityPathPriorFlat, hj] using h

/-- Global choice family along a monotone density path.  There is a single
basis family `B` (with `B j` a basis of the prior flat at `j`), and `𝒮` is the
pi-family of all certificate choices `S j ∈ spanFinset …` for `j : Fin (N+1)`,
such that for every choice `S ∈ 𝒮` and every `j ≤ N`:

* `B j ∪ ↑(S j)` is independent,
* `M.closure (B j ∪ ↑(S j)) = densityExpansion M hE κ D (P j)`,
* `↑(S j) ⊆ (D ∩ densityExpansion M hE κ D (P j)) \ M.closure (prior flat j)`,
* `κ * (S j).card + (D ∩ prior flat j).ncard
    ≤ (D ∩ densityExpansion M hE κ D (P j)).ncard`,

and the family is large: `κ ^ (Σ_{j ≤ N} d_j) ≤ 𝒮.card`, where
`d_j = natRank M (densityExpansion … (P j)) - natRank M (prior flat j)`. -/
theorem densityPath_choice_batches [DecidableEq α]
    (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D : Set α) (P : ℕ → Set α)
    (hP : Monotone P) (N : ℕ) :
    ∃ B : ℕ → Set α, ∃ 𝒮 : Finset (∀ j : Fin (N + 1), Finset α),
      𝒮 = Fintype.piFinset (fun j : Fin (N + 1) =>
        spanFinset M (densityPathPriorFlat M hE κ D P j.val)
          (densityExpansion M hE κ D (P j.val)) D
          (natRank M (densityExpansion M hE κ D (P j.val)) -
            natRank M (densityPathPriorFlat M hE κ D P j.val))) ∧
      (∀ j, M.IsBasis (B j) (densityPathPriorFlat M hE κ D P j)) ∧
      (∀ S ∈ 𝒮, ∀ j : Fin (N + 1),
        M.Indep (B j.val ∪ ↑(S j)) ∧
        M.closure (B j.val ∪ ↑(S j)) = densityExpansion M hE κ D (P j.val) ∧
        ↑(S j) ⊆ (D ∩ densityExpansion M hE κ D (P j.val)) \
          M.closure (densityPathPriorFlat M hE κ D P j.val) ∧
        κ * (S j).card +
          (D ∩ densityPathPriorFlat M hE κ D P j.val).ncard ≤
          (D ∩ densityExpansion M hE κ D (P j.val)).ncard) ∧
      κ ^ (∑ j : Fin (N + 1),
          (natRank M (densityExpansion M hE κ D (P j.val)) -
            natRank M (densityPathPriorFlat M hE κ D P j.val))) ≤ 𝒮.card := by
  classical
  -- A basis `B j` of each prior flat, chosen once and for all choices.
  have hBex : ∀ j : ℕ, ∃ B : Set α,
      M.IsBasis B (densityPathPriorFlat M hE κ D P j) := fun j =>
    M.exists_isBasis _ (densityPathPriorFlat_facts M hE κ hκ D P hP j).1.subset_ground
  choose B hB using hBex
  refine ⟨B, Fintype.piFinset (fun j : Fin (N + 1) =>
    spanFinset M (densityPathPriorFlat M hE κ D P j.val)
      (densityExpansion M hE κ D (P j.val)) D
      (natRank M (densityExpansion M hE κ D (P j.val)) -
        natRank M (densityPathPriorFlat M hE κ D P j.val))), rfl, hB, ?_, ?_⟩
  · intro S hS j
    rw [Fintype.mem_piFinset] at hS
    have hfact := densityPathPriorFlat_facts M hE κ hκ D P hP j.val
    exact densityExpansion_any_generator_step M hE κ hκ D (P j.val)
      (densityPathPriorFlat M hE κ D P j.val) hfact.1 hfact.2.1 hfact.2.2
      (B j.val) (hB j.val) (S j) (hS j)
  · -- Count: `Fintype.card_piFinset`, per-coordinate `densityExpansion_spanning_count`,
    -- and `Finset.prod_pow_eq_pow_sum`.
    have hcount : ∀ j : Fin (N + 1),
        κ ^ (natRank M (densityExpansion M hE κ D (P j.val)) -
            natRank M (densityPathPriorFlat M hE κ D P j.val)) ≤
          (spanFinset M (densityPathPriorFlat M hE κ D P j.val)
            (densityExpansion M hE κ D (P j.val)) D
            (natRank M (densityExpansion M hE κ D (P j.val)) -
              natRank M (densityPathPriorFlat M hE κ D P j.val))).card := by
      intro j
      have hfact := densityPathPriorFlat_facts M hE κ hκ D P hP j.val
      exact densityExpansion_spanning_count hE κ hκ D (P j.val)
        (densityPathPriorFlat M hE κ D P j.val) hfact.1 hfact.2.1 hfact.2.2
    rw [Fintype.card_piFinset, ← Finset.prod_pow_eq_pow_sum Finset.univ
      (fun j : Fin (N + 1) =>
        natRank M (densityExpansion M hE κ D (P j.val)) -
          natRank M (densityPathPriorFlat M hE κ D P j.val)) κ]
    exact Finset.prod_le_prod (fun j _ => Nat.zero_le _) (fun j _ => hcount j)

end TightCorner


