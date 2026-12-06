-- Prove2me | solution 1 for CompactRouting.Labeled.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:14:21.904141+00:00
-- url     : https://prove2.me/submissions/ac2d9a96-2b51-467e-83f2-d06f0050837c

import Mathlib
import Definitions.hex_fd.hex_f3.Def_CompactRouting_Labeled_Scheme
import Definitions.hex_cb.hex_05.Def_CompactRouting_Labeled_LevelLP

open TZLevelsADO

namespace TZLevelsADO

namespace TZLib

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

theorem walkLen_append (G : Graph) (W₁ W₂ : List (Fin G.m × Bool)) :
    walkLen G (W₁ ++ W₂) = walkLen G W₁ + walkLen G W₂ := by
  simp [walkLen, List.map_append, List.sum_append]

theorem walkLen_nonneg (G : Graph) (hw : G.PosWeights) (W : List (Fin G.m × Bool)) :
    0 ≤ walkLen G W := by
  unfold walkLen
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨s, _, rfl⟩ := hx
  exact (hw s.1).le

theorem dist_symm (G : Graph) (u v : Fin G.n) :
    TZLevelsADO.dist G u v = TZLevelsADO.dist G v u := by
  unfold TZLevelsADO.dist
  congr 1
  ext c
  constructor
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W u v hW, by rw [walkLen_rev, hc]⟩
  · rintro ⟨W, hW, hc⟩
    exact ⟨rev G W, isWalk_rev G W v u hW, by rw [walkLen_rev, hc]⟩

theorem lens_nonempty (G : Graph) (hc : G.Connected) (u v : Fin G.n) :
    {c : ℝ | ∃ W, IsWalk G u v W ∧ walkLen G W = c}.Nonempty := by
  obtain ⟨W, hW⟩ := hc.2 u v
  exact ⟨walkLen G W, W, hW, rfl⟩

theorem lens_bdd (G : Graph) (hw : G.PosWeights) (u v : Fin G.n) :
    BddBelow {c : ℝ | ∃ W, IsWalk G u v W ∧ walkLen G W = c} := by
  refine ⟨0, ?_⟩
  rintro c ⟨W, _, rfl⟩
  exact walkLen_nonneg G hw W

theorem dist_le_len (G : Graph) (hw : G.PosWeights) (u v : Fin G.n) (W : List (Fin G.m × Bool))
    (hW : IsWalk G u v W) : TZLevelsADO.dist G u v ≤ walkLen G W :=
  csInf_le (lens_bdd G hw u v) ⟨W, hW, rfl⟩

theorem dist_tri (G : Graph) (hw : G.PosWeights) (hc : G.Connected) (u v w : Fin G.n) :
    TZLevelsADO.dist G u w ≤ TZLevelsADO.dist G u v + TZLevelsADO.dist G v w := by
  have h1 : TZLevelsADO.dist G u w - TZLevelsADO.dist G v w ≤ TZLevelsADO.dist G u v := by
    refine le_csInf (lens_nonempty G hc u v) ?_
    rintro c ⟨W₁, hW₁, rfl⟩
    have h2 : TZLevelsADO.dist G u w - walkLen G W₁ ≤ TZLevelsADO.dist G v w := by
      refine le_csInf (lens_nonempty G hc v w) ?_
      rintro c ⟨W₂, hW₂, rfl⟩
      have := dist_le_len G hw u w _ (isWalk_append G W₁ W₂ u v w hW₁ hW₂)
      rw [walkLen_append] at this
      linarith
    linarith
  linarith

theorem distToSet_eq (G : Graph) (X : Finset (Fin G.n)) (u w : Fin G.n) (hw : w ∈ X)
    (h : ∀ x ∈ X, TZLevelsADO.dist G u w ≤ TZLevelsADO.dist G u x) :
    distToSet G X u = ((TZLevelsADO.dist G u w : ℝ) : WithTop ℝ) := by
  unfold distToSet
  exact le_antisymm (Finset.inf_le hw)
    (Finset.le_inf fun x hx => WithTop.coe_le_coe.2 (h x hx))

theorem hier_mono {G : Graph} {k : ℕ} (A : Hierarchy G k) {i j : ℕ} (h : i ≤ j) :
    A.A j ⊆ A.A i := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => simp
  | succ t ih => exact (A.mono _).trans (ih (by omega))

end TZLib

end TZLevelsADO

namespace TZLevelsADO

namespace TZLib

theorem isWalk_split (G : Graph) :
    ∀ (W₁ W₂ : List (Fin G.m × Bool)) (u v : Fin G.n),
      IsWalk G u v (W₁ ++ W₂) → ∃ x, IsWalk G u x W₁ ∧ IsWalk G x v W₂
  | [], W₂, u, v, h => ⟨u, rfl, by simpa using h⟩
  | s :: W₁, W₂, u, v, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨x, hx1, hx2⟩ := isWalk_split G W₁ W₂ _ v h2
    exact ⟨x, ⟨h1, hx1⟩, hx2⟩

theorem split_exists (G : Graph) (Pf Pg : Fin G.n → Prop) :
    ∀ (W : List (Fin G.m × Bool)) (a v : Fin G.n), IsWalk G a v W → W ≠ [] → Pf a → Pg v →
      (∀ W₁ s W₂, W = W₁ ++ s :: W₂ → Pf (G.head s) ∨ Pg (G.head s)) →
      ∃ W₁ s W₂, W = W₁ ++ s :: W₂ ∧ Pf (G.tail s) ∧ Pg (G.head s)
  | [], _, _, _, hne, _, _, _ => absurd rfl hne
  | s :: W, a, v, hW, _, hf, hg, hor => by
    obtain ⟨h1, h2⟩ := hW
    by_cases hgs : Pg (G.head s)
    · exact ⟨[], s, W, rfl, h1 ▸ hf, hgs⟩
    · have hfs : Pf (G.head s) := (hor [] s W rfl).resolve_right hgs
      cases W with
      | nil =>
        simp only [IsWalk] at h2
        exact absurd (h2 ▸ hg) hgs
      | cons t W' =>
        obtain ⟨W₁, s', W₂, he, hf', hg'⟩ := split_exists G Pf Pg (t :: W') _ v h2
          (by simp) hfs hg (fun W₁ s' W₂ he => hor (s :: W₁) s' W₂ (by rw [he]; rfl))
        exact ⟨s :: W₁, s', W₂, by rw [he]; rfl, hf', hg'⟩

/-- On a shortest walk, every vertex `y` after an edge has `d(u,y) + d(y,v) ≤ d(u,v)`. -/
theorem on_shortest {G : Graph} (hw : G.PosWeights) (u v : Fin G.n)
    (W : List (Fin G.m × Bool)) (hW : IsShortestWalk G u v W) (W₁ W₂ : List (Fin G.m × Bool))
    (s : Fin G.m × Bool) (he : W = W₁ ++ s :: W₂) :
    TZLevelsADO.dist G u (G.head s) + TZLevelsADO.dist G (G.head s) v ≤ TZLevelsADO.dist G u v := by
  obtain ⟨hW, hlen⟩ := hW
  have he' : W = (W₁ ++ [s]) ++ W₂ := by rw [he]; simp
  rw [he'] at hW
  obtain ⟨x, hx1, hx2⟩ := isWalk_split G _ _ u v hW
  have hx : x = G.head s := by
    obtain ⟨y, hy1, hy2⟩ := isWalk_split G _ _ u x hx1
    obtain ⟨_, hy3⟩ := hy2
    simp only [IsWalk] at hy3
    exact hy3.symm
  subst hx
  have a1 := dist_le_len G hw _ _ _ hx1
  have a2 := dist_le_len G hw _ _ _ hx2
  have hl : walkLen G W = walkLen G (W₁ ++ [s]) + walkLen G W₂ := by
    rw [he', walkLen_append]
  linarith

theorem dist_self_le' (G : Graph) (hw : G.PosWeights) (a : Fin G.n) :
    TZLevelsADO.dist G a a ≤ 0 := by
  have := dist_le_len G hw a a [] (by simp [IsWalk])
  simpa [walkLen] using this

theorem nil_dist {G : Graph} (u v : Fin G.n) (hW : IsShortestWalk G u v []) :
    u = v ∧ TZLevelsADO.dist G u v = 0 := by
  obtain ⟨h1, h2⟩ := hW
  simp only [IsWalk] at h1
  refine ⟨h1, ?_⟩
  rw [← h2]
  simp [walkLen]

end TZLib

end TZLevelsADO

namespace CompactRouting.Labeled

namespace CRLib

open TZLevelsADO.TZLib

theorem key (G : Graph) (k : ℕ) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)
    (hp : IsPivots A p) (u : Fin G.n) :
    ∀ d i, i + d + 1 = k →
      ∃ j, i ≤ j ∧ j < k ∧ p i u = p j u ∧ p j u ∈ A.A j ∧
        distToSet G (A.A i) u = ((TZLevelsADO.dist G u (p j u) : ℝ) : WithTop ℝ)
  | 0, i, hi => by
    have hik : i = k - 1 := by omega
    obtain ⟨⟨hm, hmin⟩, _⟩ := hp u
    subst hik
    exact ⟨k - 1, le_rfl, by omega, rfl, hm, distToSet_eq G _ u _ hm hmin⟩
  | d + 1, i, hi => by
    obtain ⟨_, hrest⟩ := hp u
    obtain ⟨heq, hne⟩ := hrest i (by omega)
    by_cases hc : distToSet G (A.A i) u = distToSet G (A.A (i + 1)) u
    · obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := key G k A p hp u d (i + 1) (by omega)
      exact ⟨j, by omega, hj2, (heq hc).trans hj3, hj4, hc.trans hj5⟩
    · obtain ⟨hm, hmin⟩ := hne hc
      exact ⟨i, le_rfl, by omega, rfl, hm, distToSet_eq G (A.A i) u (p i u) hm hmin⟩

variable {G : Graph} {k : ℕ} (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)

theorem piv (hp : IsPivots A p) (i : ℕ) (hi : i < k) (x : Fin G.n) :
    p i x ∈ A.A i ∧ distToSet G (A.A i) x = ((TZLevelsADO.dist G x (p i x) : ℝ) : WithTop ℝ) ∧
      height A i x = TZLevelsADO.dist G x (p i x) := by
  obtain ⟨j, hij, _, hpj, hmem, hd⟩ := key G k A p hp x (k - 1 - i) i (by omega)
  rw [← hpj] at hmem hd
  refine ⟨hier_mono A hij hmem, hd, ?_⟩
  unfold height
  rw [hd]
  rfl

theorem dts_eq (hp : IsPivots A p) (i : ℕ) (hi : i < k) (x : Fin G.n) :
    distToSet G (A.A i) x = ((height A i x : ℝ) : WithTop ℝ) := by
  rw [(piv A p hp i hi x).2.1, (piv A p hp i hi x).2.2]

theorem height_le (hp : IsPivots A p) (i : ℕ) (hi : i < k) (x w : Fin G.n) (hw : w ∈ A.A i) :
    height A i x ≤ TZLevelsADO.dist G x w := by
  have h := Finset.inf_le (f := fun w => ((TZLevelsADO.dist G x w : ℝ) : WithTop ℝ)) hw
  have e := dts_eq A p hp i hi x
  unfold distToSet at e
  rw [e] at h
  exact WithTop.coe_le_coe.1 h

theorem height_mono (hp : IsPivots A p) (i : ℕ) (hi : i + 1 < k) (x : Fin G.n) :
    height A i x ≤ height A (i + 1) x := by
  rw [(piv A p hp (i + 1) hi x).2.2]
  exact height_le A p hp i (by omega) x _ (A.mono i (piv A p hp (i + 1) hi x).1)

theorem dist_nonneg' (hw : G.PosWeights) (hc : G.Connected) (a b : Fin G.n) :
    0 ≤ TZLevelsADO.dist G a b := by
  refine le_csInf (lens_nonempty G hc a b) ?_
  rintro c ⟨W, _, rfl⟩
  exact walkLen_nonneg G hw W

theorem height_zero (hw : G.PosWeights) (hc : G.Connected) (hp : IsPivots A p) (x : Fin G.n) :
    height A 0 x = 0 := by
  have hk := A.pos
  have h1 := height_le A p hp 0 hk x x (by rw [A.zero]; exact Finset.mem_univ _)
  have h2 := dist_self_le' G hw x
  have h3 := (piv A p hp 0 hk x).2.2
  have h4 := dist_nonneg' hw hc x (p 0 x)
  linarith

theorem dist_pos' (hw : G.PosWeights) (hc : G.Connected) (a b : Fin G.n) (hab : a ≠ b) :
    0 < TZLevelsADO.dist G a b := by
  obtain ⟨W, hW⟩ := hc.2 a b
  cases W with
  | nil => exact absurd hW hab
  | cons s W' =>
    have hne : (Finset.univ.image G.wt).Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s.1)⟩
    set c := (Finset.univ.image G.wt).min' hne
    have hcpos : 0 < c := by
      obtain ⟨e, _, he⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
      rw [show c = G.wt e from he.symm]; exact hw e
    refine lt_of_lt_of_le hcpos (le_csInf (lens_nonempty G hc a b) ?_)
    rintro _ ⟨V, hV, rfl⟩
    cases V with
    | nil => exact absurd hV hab
    | cons t V' =>
      have h1 : c ≤ G.wt t.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h2 := walkLen_nonneg G hw V'
      have : walkLen G (t :: V') = G.wt t.1 + walkLen G V' := by simp [walkLen]
      linarith

/-- Membership in the bunch from the level-`i` test. -/
theorem not_bunch (hp : IsPivots A p) (i : ℕ) (hi : i + 1 < k) (u w : Fin G.n)
    (hw : w ∈ A.A i) (hn : w ∉ bunch A u) : height A (i + 1) u ≤ TZLevelsADO.dist G u w := by
  by_contra h
  push Not at h
  apply hn
  unfold bunch
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
  unfold bunchAt
  rw [Finset.mem_filter, dts_eq A p hp (i + 1) hi u]
  exact ⟨hw, WithTop.coe_lt_coe.2 h⟩

/-- The facts behind §4.3 (1), shared with Lemma 21. -/
theorem core (hS : IsSimple G) (hw : G.PosWeights) (hc : G.Connected)
    (hk : 2 ≤ k) (hp : IsPivots A p)
    (u v : Fin G.n) (huv : u ≠ v) (hB : v ∉ bunch A u) (hCu : v ∉ cluster A u)
    (τ : ℕ) (hτ : IsFallbackLevel A p u v τ) :
    1 ≤ τ ∧
    height A 1 v ≤ lowerM A u v τ ∧
    (∀ i < τ, height A (i + 1) u - height A i v ≤ lowerM A u v τ) ∧
    (∀ i, 1 ≤ i → i ≤ τ → |height A i u - height A i v| ≤ lowerM A u v τ) ∧
    0 < height A τ v ∧ lowerM A u v τ ≤ TZLevelsADO.dist G u v := by
  obtain ⟨hτk, hτB, hτmin⟩ := hτ
  set D := TZLevelsADO.dist G u v
  set M := lowerM A u v τ
  have hMdef : M = (insert (height A 1 v)
      ((Finset.range τ).image (fun i => height A (i + 1) u - height A i v) ∪
        (Finset.Icc 1 τ).image (fun i => |height A i u - height A i v|))).max'
      (Finset.insert_nonempty _ _) := by
    simp only [M, lowerM]
  -- p_τ(v) ≠ v
  have hpv : p τ v ≠ v := fun h => hB (h ▸ hτB)
  have hτ1 : 1 ≤ τ := by
    by_contra h0
    have h0' : τ = 0 := by omega
    subst h0'
    have := (piv A p hp 0 (by omega) v).2.2
    rw [height_zero A p hw hc hp v] at this
    have := dist_pos' hw hc v (p 0 v) (Ne.symm hpv)
    linarith
  have hsymm := dist_symm G u v
  -- the three families of bounds by D
  have b1 : height A 1 v ≤ D := by
    unfold cluster clusterAt clusterOf at hCu
    rw [Finset.mem_filter] at hCu
    have hle : distToSet G (A.A (topLevel A u + 1)) v ≤ ((D : ℝ) : WithTop ℝ) := by
      by_contra h
      push Not at h
      exact hCu ⟨Finset.mem_univ _, h⟩
    have hsub : A.A (topLevel A u + 1) ⊆ A.A 1 := hier_mono A (by omega)
    have := (Finset.inf_mono hsub (f := fun w => ((TZLevelsADO.dist G v w : ℝ) : WithTop ℝ)))
    have e := dts_eq A p hp 1 (by omega) v
    unfold distToSet at e hle
    rw [e] at this
    exact WithTop.coe_le_coe.1 (this.trans hle)
  have b2 : ∀ i < τ, height A (i + 1) u - height A i v ≤ D := by
    intro i hi
    have hpi := piv A p hp i (by omega) v
    have h1 := not_bunch A p hp i (by omega) u (p i v) hpi.1 (hτmin i hi)
    have h2 := dist_tri G hw hc u v (p i v)
    rw [hpi.2.2]
    linarith
  have b3 : ∀ i, 1 ≤ i → i ≤ τ → |height A i u - height A i v| ≤ D := by
    intro i _ hi
    have pu := piv A p hp i (by omega) u
    have pv := piv A p hp i (by omega) v
    have h1 := height_le A p hp i (by omega) u (p i v) pv.1
    have h2 := height_le A p hp i (by omega) v (p i u) pu.1
    have t1 := dist_tri G hw hc u v (p i v)
    have t2 := dist_tri G hw hc v u (p i u)
    rw [abs_le]
    constructor <;> linarith [pu.2.2, pv.2.2]
  refine ⟨hτ1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMdef]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · intro i hi
    rw [hMdef]
    refine Finset.le_max' _ (height A (i + 1) u - height A i v) ?_
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc]
    exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · intro i h1 h2
    rw [hMdef]
    refine Finset.le_max' _ (|height A i u - height A i v|) ?_
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc]
    exact Or.inr (Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩)
  · rw [(piv A p hp τ hτk v).2.2]
    exact dist_pos' hw hc v _ (Ne.symm hpv)
  · rw [hMdef]
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hy
    rcases hy with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact b1
    · exact b2 i (Finset.mem_range.1 hi)
    · exact b3 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2

/-- `h_t(v) ≤ (2t − 1) M` for `1 ≤ t ≤ τ`. -/
theorem telescope (hp : IsPivots A p) (u v : Fin G.n) (τ : ℕ) (hτk : τ < k) (M : ℝ)
    (h1 : height A 1 v ≤ M) (h2 : ∀ i < τ, height A (i + 1) u - height A i v ≤ M)
    (h3 : ∀ i, 1 ≤ i → i ≤ τ → |height A i u - height A i v| ≤ M) :
    ∀ t, 1 ≤ t → t ≤ τ → height A t v ≤ (2 * (t : ℝ) - 1) * M := by
  intro t ht1 htτ
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · norm_num
      exact h1
    · have ih' := ih htpos (by omega)
      have a := h2 t (by omega)
      have b := (abs_le.1 (h3 (t + 1) (by omega) htτ)).1
      push_cast
      linarith

end CRLib

end CompactRouting.Labeled

namespace CompactRouting.Labeled

namespace CRLib

open TZLevelsADO.TZLib

variable {G : Graph} {k : ℕ} (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)

/-- Lemma 5 of the paper. -/
theorem in_cluster (hw : G.PosWeights) (hc : G.Connected) (hp : IsPivots A p) (i : ℕ)
    (hi : i < k) (u v : Fin G.n)
    (h : (((TZLevelsADO.dist G u v + height A i u : ℝ)) : WithTop ℝ) <
      distToSet G (A.A (i + 1)) v) :
    v ∈ cluster A (p i u) := by
  have pu := piv A p hp i hi u
  unfold cluster clusterAt clusterOf
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have htri := dist_tri G hw hc (p i u) u v
  rw [dist_symm G (p i u) u] at htri
  have hil : i ≤ topLevel A (p i u) := by
    unfold topLevel
    exact Nat.le_findGreatest (by omega) pu.1
  have hsub : A.A (topLevel A (p i u) + 1) ⊆ A.A (i + 1) := hier_mono A (by omega)
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h (Finset.inf_mono hsub))
  rw [pu.2.2]
  exact WithTop.coe_le_coe.2 (by linarith)

theorem eq2 (hw : G.PosWeights) (hc : G.Connected) (hp : IsPivots A p)
    (u v : Fin G.n) (τ : ℕ) (hτk : τ < k) (i : ℕ) (hi : i < τ) :
    levelRoute A p u v τ i ≤
      TZLevelsADO.dist G u v + 2 * height A i u +
        2 * height A τ v *
          (if height A (i + 1) v - height A i u ≤ TZLevelsADO.dist G u v then 1 else 0) := by
  have pu := piv A p hp i (by omega) u
  have pv := piv A p hp τ hτk v
  have s1 := dist_symm G (p i u) u
  have s2 := dist_symm G (p τ v) v
  have hτv : 0 ≤ height A τ v := by rw [pv.2.2]; exact dist_nonneg' hw hc _ _
  have hD := dist_nonneg' hw hc u v
  unfold levelRoute
  split_ifs with hC hI hI
  · have t := dist_tri G hw hc (p i u) u v
    nlinarith
  · have t := dist_tri G hw hc (p i u) u v
    nlinarith
  · have t := dist_tri G hw hc u v (p τ v)
    linarith
  · exfalso
    apply hC
    refine in_cluster A p hw hc hp i (by omega) u v ?_
    rw [dts_eq A p hp (i + 1) (by omega) v]
    exact WithTop.coe_lt_coe.2 (by push Not at hI; linarith)

end CRLib

end CompactRouting.Labeled

namespace CompactRouting.Labeled

namespace CRLib

open TZLevelsADO.TZLib

theorem lemma9_main {G : Graph} {k : ℕ} (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n)
    (hS : IsSimple G) (hW : G.PosWeights) (hC : G.Connected)
    (hk : 2 ≤ k) (hp : IsPivots A p)
    (u v : Fin G.n) (huv : u ≠ v) (hB : v ∉ bunch A u) (hCu : v ∉ cluster A u)
    (τ : ℕ) (hτ : IsFallbackLevel A p u v τ) (π : ℕ → ℝ) (z : ℝ)
    (hF : LPFeasible A u v τ π z) :
    ∑ i ∈ Finset.range τ, π i * levelRoute A p u v τ i ≤ (1 + z) * TZLevelsADO.dist G u v := by
  obtain ⟨hτ1, c1, c2, c3, c4, c5⟩ := core A p hS hW hC hk hp u v huv hB hCu τ hτ
  have hτk := hτ.1
  obtain ⟨hπ0, hπ1, hcon⟩ := hF
  set D := TZLevelsADO.dist G u v
  set M := lowerM A u v τ
  have tel := telescope A p hp u v τ hτk M c1 c2 c3 τ hτ1 le_rfl
  have hτr : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
  have hM : 0 < M := by
    by_contra h
    push Not at h
    have : (2 * (τ : ℝ) - 1) * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hτv : 0 ≤ height A τ v := c4.le
  have hhu : ∀ i < τ, 0 ≤ height A i u := by
    intro i hi
    rw [(piv A p hp i (by omega) u).2.2]
    exact dist_nonneg' hW hC _ _
  -- lpCost is nonnegative
  have cost_nn : ∀ d, 0 ≤ lpCost A u v τ π d := by
    intro d
    unfold lpCost
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    refine mul_nonneg (hπ0 i hi') ?_
    have := hhu i hi'
    split_ifs <;> nlinarith
  have hMθ : M ∈ thetaSet A u v τ := by
    unfold thetaSet
    exact Finset.mem_insert_self _ _
  have hz : 0 ≤ z := by
    have h1 := hcon M hMθ
    have h2 := cost_nn M
    by_contra hz
    push Not at hz
    have : z * M < 0 := mul_neg_of_neg_of_pos hz hM
    linarith
  -- the largest element of Θ below D
  have hne : ((thetaSet A u v τ).filter (· ≤ D)).Nonempty :=
    ⟨M, Finset.mem_filter.2 ⟨hMθ, c5⟩⟩
  set ds := ((thetaSet A u v τ).filter (· ≤ D)).max' hne
  have hds_mem := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  have hMds : M ≤ ds := Finset.le_max' _ M (Finset.mem_filter.2 ⟨hMθ, c5⟩)
  have hiff : ∀ i < τ, (height A (i + 1) v - height A i u ≤ D ↔
      height A (i + 1) v - height A i u ≤ ds) := by
    intro i hi
    constructor
    · intro h
      by_cases hle : height A (i + 1) v - height A i u ≤ M
      · exact hle.trans hMds
      · push Not at hle
        refine Finset.le_max' ((thetaSet A u v τ).filter (· ≤ D)) _ (Finset.mem_filter.2 ⟨?_, h⟩)
        unfold thetaSet
        refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hle⟩
    · intro h
      exact h.trans hds_mem.2
  have hcostD : lpCost A u v τ π D = lpCost A u v τ π ds := by
    unfold lpCost
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hiff i (Finset.mem_range.1 hi)
    by_cases h : height A (i + 1) v - height A i u ≤ D
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  have hcost : lpCost A u v τ π D ≤ z * D := by
    rw [hcostD]
    exact (hcon ds hds_mem.1).trans (mul_le_mul_of_nonneg_left hds_mem.2 hz)
  -- sum the per-level bounds
  have hsum : ∑ i ∈ Finset.range τ, π i * levelRoute A p u v τ i ≤
      ∑ i ∈ Finset.range τ, π i * (D + (2 * height A i u + 2 * height A τ v *
        (if height A (i + 1) v - height A i u ≤ D then 1 else 0))) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    refine mul_le_mul_of_nonneg_left ?_ (hπ0 i hi')
    have := eq2 A p hW hC hp u v τ hτk i hi'
    linarith
  have hsplit : ∑ i ∈ Finset.range τ, π i * (D + (2 * height A i u + 2 * height A τ v *
        (if height A (i + 1) v - height A i u ≤ D then 1 else 0))) =
      D * ∑ i ∈ Finset.range τ, π i + lpCost A u v τ π D := by
    unfold lpCost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit, hπ1] at hsum
  linarith

end CRLib

end CompactRouting.Labeled

open TZLevelsADO CompactRouting.Labeled in
theorem solution (G : Graph) (hS : IsSimple G) (hW : G.PosWeights) (hC : G.Connected)
    (k : ℕ) (hk : 2 ≤ k) (A : Hierarchy G k) (p : ℕ → Fin G.n → Fin G.n) (hp : IsPivots A p)
    (u v : Fin G.n) (huv : u ≠ v) (hB : v ∉ bunch A u) (hCu : v ∉ cluster A u)
    (τ : ℕ) (hτ : IsFallbackLevel A p u v τ) :
    ∀ (π : ℕ → ℝ) (z : ℝ), LPFeasible A u v τ π z →
      ∑ i ∈ Finset.range τ, π i * levelRoute A p u v τ i ≤ (1 + z) * dist G u v :=
  fun π z hF => CRLib.lemma9_main A p hS hW hC hk hp u v huv hB hCu τ hτ π z hF

#print axioms solution
