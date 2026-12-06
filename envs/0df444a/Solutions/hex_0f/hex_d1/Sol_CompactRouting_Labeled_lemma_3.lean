-- Prove2me | solution 1 for CompactRouting.Labeled.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:04:02.351816+00:00
-- url     : https://prove2.me/submissions/45f9c300-5fe4-42d6-bb7e-7332fdab4c05

import Mathlib
import Definitions.hex_fd.hex_f3.Def_CompactRouting_Labeled_Scheme
import Definitions.hex_34.hex_88.Def_CompactRouting_Labeled_Clusters

open TZLevelsADO

namespace CompactRouting.Labeled

namespace L3Proof

/-- Reverse a walk: reverse the list and flip each orientation. -/
def rev (G : Graph) (W : List (Fin G.m × Bool)) : List (Fin G.m × Bool) :=
  (W.map fun s => (s.1, !s.2)).reverse

theorem isWalk_append (G : Graph) :
    ∀ (W₁ W₂ : List (Fin G.m × Bool)) (u x v : Fin G.n),
      IsWalk G u x W₁ → IsWalk G x v W₂ → IsWalk G u v (W₁ ++ W₂)
  | [], W₂, u, x, v, h₁, h₂ => by
    simp only [IsWalk] at h₁
    subst h₁
    simpa using h₂
  | s :: W₁, W₂, u, x, v, h₁, h₂ => by
    obtain ⟨h1, h1'⟩ := h₁
    exact ⟨h1, isWalk_append G W₁ W₂ _ x v h1' h₂⟩

theorem isWalk_rev (G : Graph) :
    ∀ (W : List (Fin G.m × Bool)) (u v : Fin G.n), IsWalk G u v W → IsWalk G v u (rev G W)
  | [], u, v, h => by
    simp only [IsWalk] at h
    subst h
    simp [rev, IsWalk]
  | s :: W, u, v, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := isWalk_rev G W _ v h2
    have : rev G (s :: W) = rev G W ++ [(s.1, !s.2)] := by
      simp [rev]
    rw [this]
    refine isWalk_append G _ _ v (G.head s) u ih ?_
    refine ⟨?_, ?_⟩
    · cases hs : s.2 <;> simp [Graph.tail, Graph.head, hs]
    · show G.head (s.1, !s.2) = u
      rw [← h1]
      cases hs : s.2 <;> simp [Graph.tail, Graph.head, hs]

theorem walkLen_rev (G : Graph) (W : List (Fin G.m × Bool)) :
    walkLen G (rev G W) = walkLen G W := by
  simp [walkLen, rev, List.map_reverse, List.sum_reverse, Function.comp_def]

theorem dist_symm (G : Graph) (u v : Fin G.n) : TZLevelsADO.dist G u v = TZLevelsADO.dist G v u := by
  unfold TZLevelsADO.dist
  congr 1
  ext c
  constructor
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W u v hW, by rw [walkLen_rev, hc]⟩
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W v u hW, by rw [walkLen_rev, hc]⟩

theorem distToSet_eq (G : Graph) (X : Finset (Fin G.n)) (u w : Fin G.n) (hw : w ∈ X)
    (h : ∀ x ∈ X, dist G u w ≤ dist G u x) :
    distToSet G X u = ((dist G u w : ℝ) : WithTop ℝ) := by
  unfold distToSet
  exact le_antisymm (Finset.inf_le hw)
    (Finset.le_inf fun x hx => WithTop.coe_le_coe.2 (h x hx))

/-- Key claim: the pivot `p_i(u)` equals `p_j(u)` for a level `j ≥ i` at which it is a closest
vertex of `A_j` and strictly closer than `A_{j+1}`. -/
theorem key (G : Graph) (k : ℕ) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)
    (hp : IsPivots A p) (u : Fin G.n) :
    ∀ d i, i + d + 1 = k →
      ∃ j, i ≤ j ∧ j < k ∧ p i u = p j u ∧ p j u ∈ A.A j ∧
        ((dist G u (p j u) : ℝ) : WithTop ℝ) < distToSet G (A.A (j + 1)) u
  | 0, i, hi => by
    have hik : i = k - 1 := by omega
    obtain ⟨⟨hm, _⟩, _⟩ := hp u
    refine ⟨i, le_rfl, by omega, rfl, by rw [hik]; exact hm, ?_⟩
    have : i + 1 = k := by omega
    rw [this, A.last]
    simp [distToSet]
  | d + 1, i, hi => by
    obtain ⟨_, hrest⟩ := hp u
    obtain ⟨heq, hne⟩ := hrest i (by omega)
    by_cases hc : distToSet G (A.A i) u = distToSet G (A.A (i + 1)) u
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := key G k A p hp u d (i + 1) (by omega)
      exact ⟨j, by omega, hj2, (heq hc).trans hj3, hj4, hj5⟩
    · obtain ⟨hm, hmin⟩ := hne hc
      refine ⟨i, le_rfl, by omega, rfl, hm, ?_⟩
      have e := distToSet_eq G (A.A i) u (p i u) hm hmin
      rw [← e]
      refine lt_of_le_of_ne ?_ hc
      exact Finset.inf_mono (A.mono i)

theorem main (G : Graph) (k : ℕ) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)
    (hp : IsPivots A p) (u : Fin G.n) (i : ℕ) (hi : i < k) :
    p i u ∈ bunch A u ∧ u ∈ cluster A (p i u) := by
  obtain ⟨j, hij, hjk, hpj, hmem, hlt⟩ := key G k A p hp u (k - 1 - i) i (by omega)
  rw [hpj]
  constructor
  · unfold bunch
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.2 hjk, ?_⟩
    unfold bunchAt
    rw [Finset.mem_filter]
    exact ⟨hmem, hlt⟩
  · unfold cluster clusterAt clusterOf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [dist_symm]
    refine lt_of_lt_of_le hlt ?_
    -- `A_{ℓ+1} ⊆ A_{j+1}` where `ℓ = topLevel A (p j u) ≥ j`
    have hjl : j ≤ topLevel A (p j u) := by
      unfold topLevel
      exact Nat.le_findGreatest (by omega) hmem
    have hsub : A.A (topLevel A (p j u) + 1) ⊆ A.A (j + 1) := by
      have : ∀ t, A.A (j + 1 + t) ⊆ A.A (j + 1) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => exact (A.mono _).trans ih
      have h2 := this (topLevel A (p j u) - j)
      have h3 : j + 1 + (topLevel A (p j u) - j) = topLevel A (p j u) + 1 := by omega
      rwa [h3] at h2
    exact Finset.inf_mono hsub

end L3Proof

end CompactRouting.Labeled

open TZLevelsADO CompactRouting.Labeled in
theorem solution (G : Graph) (hS : IsSimple G) (hW : G.PosWeights) (hC : G.Connected)
    (k : ℕ) (hk : 2 ≤ k) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n) (hp : IsPivots A p) :
    ∀ u : Fin G.n, ∀ i < k, p i u ∈ bunch A u ∧ u ∈ cluster A (p i u) :=
  fun u i hi => L3Proof.main G k A p hp u i hi

#print axioms solution
