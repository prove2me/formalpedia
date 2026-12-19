-- Prove2me | solution 1 for AirrW2GreedyTreeDist.star4_distRadius_lt_path4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:51:19.158278+00:00
-- url     : https://prove2.me/submissions/f780be58-b02f-47ff-967c-c2ad02839ea6

import Mathlib
import Definitions.hex_51.hex_01.Def_AirrW2GreedyTreeDist
set_option autoImplicit false
open SimpleGraph Finset
open AirrW2GreedyTreeDist

namespace AirrW2GreedyTreeDist.S4

def reachN {n : ℕ} (A : Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | m+1, u, v => ∃ w, A u w ∧ reachN A m w v

theorem walk_iff {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (u v : Fin n) :
    (∃ p : G.Walk u v, p.length = m) ↔ reachN (fun a b => G.Adj a b) m u v := by
  induction m generalizing u with
  | zero =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons h q => simp at hp
    · rintro rfl; exact ⟨Walk.nil, rfl⟩
  | succ m ih =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons h q =>
        simp at hp
        exact ⟨_, h, (ih _).1 ⟨q, hp⟩⟩
    · rintro ⟨w, h, hr⟩
      obtain ⟨q, hq⟩ := (ih _).2 hr
      exact ⟨Walk.cons h q, by simp [hq]⟩

theorem dist_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (k : ℕ)
    (h1 : reachN (fun a b => G.Adj a b) k u v)
    (h2 : ∀ m < k, ¬ reachN (fun a b => G.Adj a b) m u v) : G.dist u v = k := by
  obtain ⟨p, hp⟩ := (walk_iff G k u v).2 h1
  have hr : G.Reachable u v := ⟨p⟩
  apply le_antisymm
  · rw [← hp]; exact dist_le p
  · by_contra hlt
    push Not at hlt
    obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    exact h2 _ hlt ((walk_iff G _ u v).1 ⟨q, hq⟩)


instance reachDec {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] :
    ∀ (m : ℕ) (u v : Fin n), Decidable (reachN A m u v)
  | 0, u, v => by unfold reachN; infer_instance
  | m+1, u, v => by
    unfold reachN
    haveI := fun w => reachDec A m w v
    infer_instance

instance adj3 : DecidableRel (completeTree 4 3).Adj := fun u v => by
  unfold completeTree completeTreeParent; simp only; infer_instance
instance adj2 : DecidableRel (completeTree 4 2).Adj := fun u v => by
  unfold completeTree completeTreeParent; simp only; infer_instance

def d3 (u v : Fin 4) : ℕ := if u = v then 0 else if u.val = 0 ∨ v.val = 0 then 1 else 2
-- path: 3-1-0-2
def d2 : Fin 4 → Fin 4 → ℕ
  | u, v => (![![0,1,1,2],![1,0,2,1],![1,2,0,3],![2,1,3,0]] : Matrix (Fin 4) (Fin 4) ℕ) u v

theorem dist3 (u v : Fin 4) : (completeTree 4 3).dist u v = d3 u v := by
  apply dist_eq
  · revert u v; decide
  · revert u v; decide

theorem dist2 (u v : Fin 4) : (completeTree 4 2).dist u v = d2 u v := by
  apply dist_eq
  · revert u v; decide
  · revert u v; decide


theorem quad3 (x : Fin 4 → ℝ) : distQuad (completeTree 4 3) x ≤ (47/10) * ∑ u : Fin 4, (x u)^2 := by
  unfold distQuad
  simp only [Fin.sum_univ_four, dist3]
  simp [d3, Fin.ext_iff]
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 3),
    sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3),
    sq_nonneg (x 0 - (x 1 + x 2 + x 3)/2), sq_nonneg (x 0 - (x 1 + x 2 + x 3)/3),
    sq_nonneg (x 0 - (x 1 + x 2 + x 3)/4)]

theorem quad2 : distQuad (completeTree 4 2) (fun _ => 1/2) = 5 := by
  unfold distQuad
  simp only [Fin.sum_univ_four, dist2]
  simp [d2]
  norm_num

theorem main : distRadius (completeTree 4 3) < distRadius (completeTree 4 2) := by
  have hne : ∀ G : SimpleGraph (Fin 4), ({ r : ℝ | ∃ x : Fin 4 → ℝ, (∑ u : Fin 4, (x u) ^ 2 = 1) ∧ r = distQuad G x }).Nonempty := by
    intro G
    exact ⟨_, fun i => if i = 0 then 1 else 0, by simp [Fin.sum_univ_four], rfl⟩
  have h1 : distRadius (completeTree 4 3) ≤ 47/10 := by
    apply csSup_le (hne _)
    rintro r ⟨x, hx, rfl⟩
    have := quad3 x
    rw [hx] at this; linarith
  have hbdd : BddAbove { r : ℝ | ∃ x : Fin 4 → ℝ, (∑ u : Fin 4, (x u) ^ 2 = 1) ∧ r = distQuad (completeTree 4 2) x } := by
    refine ⟨6, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    have : distQuad (completeTree 4 2) x ≤ 6 * ∑ u : Fin 4, (x u)^2 := by
      unfold distQuad
      simp only [Fin.sum_univ_four, dist2]
      simp [d2]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 3),
        sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3)]
    rw [hx] at this; linarith
  have h2 : (5:ℝ) ≤ distRadius (completeTree 4 2) := by
    apply le_csSup hbdd
    refine ⟨fun _ => 1/2, ?_, quad2.symm⟩
    simp [Fin.sum_univ_four]; norm_num
  linarith

end AirrW2GreedyTreeDist.S4

theorem solution : AirrW2GreedyTreeDist.distRadius (AirrW2GreedyTreeDist.completeTree 4 3) < AirrW2GreedyTreeDist.distRadius (AirrW2GreedyTreeDist.completeTree 4 2) :=
  AirrW2GreedyTreeDist.S4.main
