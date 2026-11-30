-- Prove2me | Definitions.hex_81.hex_27.Def_CB_174
-- name    : CB_174
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:09:44.248579+00:00
-- url     : https://prove2.me/theorems/81271a55-5a42-5e1d-9e1e-b3b4b7e095b5
-- title:
--   Coordinating Boundaries library, part 174
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.T35.T35` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Theorems.hex_a3.hex_70.Thm_CoordBoundaries_Throughput_lemma_2_2
import Theorems.hex_a1.hex_9a.Thm_CoordBoundaries_Throughput_lemma_3_2
import Theorems.hex_1f.hex_2a.Thm_CoordBoundaries_Throughput_lemma_3_3
import Theorems.hex_52.hex_92.Thm_CoordBoundaries_Throughput_lemma_3_4

section
open Classical
namespace CoordBoundaries.Throughput
namespace T35
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem y_nonneg (j : Fin I.n) (k : Fin P.len) : 0 ≤ s.y j k :=
  Finset.sum_nonneg fun C _ => s.x_nonneg k C
theorem yN_nonneg (j : Fin I.n) (t : ℕ) : 0 ≤ s.yN j t := by
  unfold ConfigSol.yN; split_ifs
  · exact y_nonneg s j _
  · exact le_refl 0
theorem yN_add_yN_le (j : Fin I.n) (t₁ t₂ : ℕ) (h : t₁ ≠ t₂) :
    s.yN j t₁ + s.yN j t₂ ≤ s.yj j := by
  unfold ConfigSol.yN ConfigSol.yj
  by_cases h1 : t₁ < P.len <;> by_cases h2 : t₂ < P.len <;>
    simp only [h1, h2, dite_true, dite_false]
  · have hne : (⟨t₁, h1⟩ : Fin P.len) ≠ ⟨t₂, h2⟩ := fun e => h (congrArg Fin.val e)
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => y_nonneg s j k)
  · simp only [add_zero]
    exact Finset.single_le_sum (fun k _ => y_nonneg s j k) (Finset.mem_univ _)
  · simp only [zero_add]
    exact Finset.single_le_sum (fun k _ => y_nonneg s j k) (Finset.mem_univ _)
  · simp only [add_zero]; exact Finset.sum_nonneg fun k _ => y_nonneg s j k
theorem yj_nonneg (j : Fin I.n) : 0 ≤ s.yj j := Finset.sum_nonneg fun k _ => y_nonneg s j k
theorem F_nonneg : 0 ≤ s.F := Finset.sum_nonneg fun j _ => yj_nonneg s j
theorem F_eq_L_add_G : s.F = s.L + s.G := by
  unfold ConfigSol.F ConfigSol.L ConfigSol.G
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P.IsLocal]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact Finset.filter_congr (fun x _ => Iff.rfl)
theorem e_nonneg (j : Fin I.n) (hj : P.IsGlobal j) : 0 ≤ s.e j := by
  have h := yN_add_yN_le s j _ _ hj
  have h1 := s.job_le j
  have ha := yN_nonneg s j (P.BL j)
  have hb := yN_nonneg s j (P.BR j)
  unfold ConfigSol.e ConfigSol.a ConfigSol.b
  have : s.yj j ≤ 1 := h1
  nlinarith [sq_nonneg (s.yN j (P.BL j) - s.yN j (P.BR j))]
theorem sum_e_le_D : ∑ j ∈ Finset.univ.filter P.IsGlobal, s.e j ≤ s.Dagg := by
  unfold ConfigSol.Dagg ConfigSol.G ConfigSol.W
  rw [Finset.sum_div, le_sub_iff_add_le, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hg : P.IsGlobal j := (Finset.mem_filter.1 hj).2
  have h := yN_add_yN_le s j _ _ hg
  unfold ConfigSol.e ConfigSol.a ConfigSol.b
  linarith
theorem pair_sum_le (X : Finset (Fin I.n × Fin I.n)) (hX : s.IsMaximalCrossMatching X) :
    ∑ e ∈ X, (s.e e.1 + s.e e.2) ≤ ∑ j ∈ Finset.univ.filter P.IsGlobal, s.e j := by
  obtain ⟨h1, h2, -⟩ := hX
  rw [Finset.sum_add_distrib]
  have inj1 : Set.InjOn Prod.fst (X : Set (Fin I.n × Fin I.n)) := by
    intro e he e' he' h; by_contra hne; exact (h2 e he e' he' hne).1 h
  have inj2 : Set.InjOn Prod.snd (X : Set (Fin I.n × Fin I.n)) := by
    intro e he e' he' h; by_contra hne; exact (h2 e he e' he' hne).2.2.2 h
  rw [← Finset.sum_image (f := s.e) inj1, ← Finset.sum_image (f := s.e) inj2]
  have hdisj : Disjoint (X.image Prod.fst) (X.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨e', he', hee⟩ := Finset.mem_image.1 hj'
    by_cases hq : e = e'
    · subst hq
      have := (h1 e he).2.2
      unfold Partition.Cross at this; rw [hee] at this; omega
    · exact (h2 e he e' he' hq).2.1 hee.symm
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hj with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h; exact (h1 e he).1.1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h; exact (h1 e he).2.1.1
  · intro j hj _; exact e_nonneg s j (Finset.mem_filter.1 hj).2
theorem crossColl (X : Finset (Fin I.n × Fin I.n)) (hX : s.IsMaximalCrossMatching X) :
    P.IsCrossCollection X :=
  ⟨fun e he => ⟨(hX.1 e he).1.1, (hX.1 e he).2.1.1, (hX.1 e he).2.2⟩, hX.2.1⟩
theorem coord_global (X : Finset (Fin I.n × Fin I.n)) (Jm : Finset (Fin I.n)) :
    ∀ j ∈ s.coordSet X Jm, P.IsGlobal j := by
  intro j hj; exact (Finset.mem_filter.1 hj).2.1.1
theorem coord_noncrossing (X : Finset (Fin I.n × Fin I.n)) (hX : s.IsMaximalCrossMatching X)
    (Jm : Finset (Fin I.n)) : P.Noncrossing (s.coordSet X Jm) := by
  intro j hj k hk hc
  have hj' := (Finset.mem_filter.1 hj).2
  have hk' := (Finset.mem_filter.1 hk).2
  rcases hX.2.2 j k hj'.1 hk'.1 hc with h | h
  · exact hj'.2.1 h
  · exact hk'.2.1 h
theorem slot_disjoint (ω : Tuple I P) (hω : ω ∈ outcomes P K) (σ τ : Slot I P) (hne : σ ≠ τ)
    (i : Fin I.m) (u v : ℝ) (hσ : s.slotExec ω σ = some (i, u))
    (hτ : s.slotExec ω τ = some (i, v)) :
    u + I.p σ.2 ≤ v ∨ v + I.p τ.2 ≤ u := by
  obtain ⟨B, j⟩ := σ
  obtain ⟨B', k⟩ := τ
  unfold ConfigSol.slotExec at hσ hτ
  simp only at hσ hτ
  split_ifs at hσ hτ with hj hk
  have hcB : ∀ B, ω B ∈ P.configs K B := fun B => Fintype.mem_piFinset.1 hω B
  have wB := s.store_ok B (ω B) (hcB B)
  have wB' := s.store_ok B' (ω B') (hcB B')
  simp only
  by_cases hBB : B = B'
  · subst hBB
    have hjk : j ≠ k := fun h => hne (by rw [h])
    exact wB.1.2 j k i u v hjk hσ hτ
  · have e1 := wB.2.2 j i u hσ
    have e2 := wB'.2.2 k i v hτ
    unfold Partition.ExecIn at e1 e2
    rcases lt_or_gt_of_ne hBB with h | h
    · left
      have : P.hi B ≤ P.lo B' := by
        unfold Partition.hi Partition.lo
        apply P.pt_mono.monotone
        rw [Fin.le_def]; simp; exact h
      have : (P.hi B : ℝ) ≤ P.lo B' := by exact_mod_cast this
      linarith [e1.2, e2.1]
    · right
      have : P.hi B' ≤ P.lo B := by
        unfold Partition.hi Partition.lo
        apply P.pt_mono.monotone
        rw [Fin.le_def]; simp; exact h
      have : (P.hi B' : ℝ) ≤ P.lo B := by exact_mod_cast this
      linarith [e1.1, e2.2]
theorem matchSched_spec (ω : Tuple I P) (M : Finset (Fin I.n × Slot I P))
    (hM : s.IsMatching ω M) (j : Fin I.n) (i : Fin I.m) (S : ℝ)
    (h : s.matchSched ω M j = some (i, S)) :
    ∃ σ u, (j, σ) ∈ M ∧ s.slotExec ω σ = some (i, u) ∧ S = max (I.r j : ℝ) u ∧
      max (I.r j : ℝ) u + I.p j ≤ min (I.d j : ℝ) (u + I.p σ.2) := by
  unfold ConfigSol.matchSched at h
  split_ifs at h with hex
  · have hmem := Classical.choose_spec hex
    obtain ⟨i', u, hsl, hc⟩ := hM.1 _ hmem
    simp only at hsl hc
    rw [hsl] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, u, hmem, hsl, rfl, hc⟩
theorem matchSched_feasible (ω : Tuple I P) (hω : ω ∈ outcomes P K)
    (M : Finset (Fin I.n × Slot I P)) (hM : s.IsMatching ω M) :
    Feasible I (s.matchSched ω M) ∧ (scheduled (s.matchSched ω M)).card = M.card := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j i S h
    obtain ⟨σ, u, -, -, rfl, hc⟩ := matchSched_spec s ω M hM j i S h
    refine ⟨le_max_left _ _, ?_⟩
    exact le_trans hc (min_le_left _ _)
  · intro j k i S S' hjk h1 h2
    obtain ⟨σ, u, hm1, hs1, rfl, hc1⟩ := matchSched_spec s ω M hM j i S h1
    obtain ⟨τ, v, hm2, hs2, rfl, hc2⟩ := matchSched_spec s ω M hM k i S' h2
    have hne : σ ≠ τ := by
      intro h; subst h
      exact hjk (congrArg Prod.fst (hM.2.2 _ hm1 _ hm2 rfl))
    have c1 := le_trans hc1 (min_le_right _ _)
    have c2 := le_trans hc2 (min_le_right _ _)
    rcases slot_disjoint s ω hω σ τ hne i u v hs1 hs2 with h | h
    · left; linarith [le_max_right (I.r k : ℝ) v]
    · right; linarith [le_max_right (I.r j : ℝ) u]
  · have hsch : scheduled (s.matchSched ω M) = M.image Prod.fst := by
      ext j
      simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨⟨i, S⟩, hs⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨σ, -, hm, -⟩ := matchSched_spec s ω M hM j i S hs
        exact ⟨(j, σ), hm, rfl⟩
      · rintro ⟨e, he, rfl⟩
        have hex : ∃ σ, (e.1, σ) ∈ M := ⟨e.2, he⟩
        unfold ConfigSol.matchSched
        rw [dif_pos hex]
        obtain ⟨i', u, hsl, -⟩ := hM.1 _ (Classical.choose_spec hex)
        simp only at hsl
        rw [hsl]; rfl
    rw [hsch, Finset.card_image_of_injOn]
    intro e he e' he' h
    exact hM.2.1 e he e' he' h
theorem coupling_bound (μ : Tuple I P → ℝ) (κ : Tuple I P × Tuple I P → ℝ) (hκ : s.IsCoupling μ κ)
    (f g : Tuple I P → ℕ) :
    16 / 17 * s.Eprod (fun ω => (f ω : ℝ)) + 1 / 17 * ∑ ω ∈ outcomes P K, μ ω * (g ω : ℝ) ≤
      ∑ w ∈ outcomes P K ×ˢ outcomes P K, κ w * (max (f w.1) (g w.2) : ℝ) := by
  obtain ⟨hnn, -, h1, h2⟩ := hκ
  have hA : s.Eprod (fun ω => (f ω : ℝ)) =
      ∑ w ∈ outcomes P K ×ˢ outcomes P K, κ w * (f w.1 : ℝ) := by
    unfold ConfigSol.Eprod
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro ω hω
    rw [← h1 ω hω, Finset.sum_mul]
  have hB : ∑ ω ∈ outcomes P K, μ ω * (g ω : ℝ) =
      ∑ w ∈ outcomes P K ×ˢ outcomes P K, κ w * (g w.2 : ℝ) := by
    rw [Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro ω' hω'
    rw [← h2 ω' hω', Finset.sum_mul]
  rw [hA, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hk := hnn w
  have hm1 : (f w.1 : ℝ) ≤ (max (f w.1) (g w.2) : ℝ) := by
    exact_mod_cast le_max_left _ _
  have hm2 : (g w.2 : ℝ) ≤ (max (f w.1) (g w.2) : ℝ) := by
    exact_mod_cast le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hm1 hk, mul_le_mul_of_nonneg_left hm2 hk]
end T35
end CoordBoundaries.Throughput
namespace CoordBoundaries.Throughput
namespace T35
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem guarantee (hI : I.Valid) {Δ q : ℕ}
    (hq : 100 ≤ q) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ)
    (hD₁ : s.DenseBlocks Δ q) (hD₂ : s.DenseSuper q)
    (X : Finset (Fin I.n × Fin I.n)) (hX : s.IsMaximalCrossMatching X)
    (Jm : Finset (Fin I.n)) (hJm : (Jm.card : ℝ) ≤ eta q * s.F)
    (side : Fin I.n → Bool) (hside : s.SideRule side)
    (hlaw : ∃ μ, IsLaw P K μ ∧ s.HasMarginals μ ∧ Separates P μ (s.coordSet X Jm)) :
    s.AlgOneGuarantee X Jm side (s.L + 13 / 17 * s.G - 8 * eta q * s.F) := by
  refine ⟨hlaw, fun ω hω M hM => matchSched_feasible s ω hω M hM, ?_, ?_⟩
  · obtain ⟨μ, hμ, hm, hsep⟩ := hlaw
    exact (lemma_3_3 hI s X hX Jm side hside μ hμ hm hsep).1
  · intro μ hμ hm hsep κ hκ
    have hc := coupling_bound s μ κ hκ (fun ω => s.Ax ω)
      (fun ω => s.Akeep side (s.coordSet X Jm) ω)
    have h32 := lemma_3_2 hI hq hK hΔ s hD₁ hD₂ X (crossColl s X hX)
    obtain ⟨-, h33a, h33b⟩ := lemma_3_3 hI s X hX Jm side hside μ hμ hm hsep
    have h34 : ∑ e ∈ X, (1 / 16 - 3 / 4 * (s.e e.1 + s.e e.2)) ≤
        ∑ e ∈ X, (s.a e.1 * s.b e.1) * (s.a e.2 * s.b e.2) :=
      Finset.sum_le_sum fun e he => lemma_3_4 hI s e.1 e.2 (hX.1 e he).1 (hX.1 e he).2.1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h34
    simp only [Finset.sum_const, nsmul_eq_mul] at h34
    have hQ := le_trans (pair_sum_le s X hX) (sum_e_le_D s)
    have hFLG := F_eq_L_add_G s
    have hF0 := F_nonneg s
    have heta : 0 ≤ eta q := by unfold eta; positivity
    have hηF : 0 ≤ eta q * s.F := mul_nonneg heta hF0
    unfold ConfigSol.Dagg at hQ h33b
    linarith
end T35
end CoordBoundaries.Throughput
open CoordBoundaries.Throughput in
theorem t35_main_local {I : Instance} (hI : I.Valid) {P : Partition I.T} {K Δ q : ℕ}
    (hq : 100 ≤ q) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (s : ConfigSol I P K)
    (hD₁ : s.DenseBlocks Δ q) (hD₂ : s.DenseSuper q) :
    (∀ π, s.FullConsistent π →
      ∀ X, s.IsMaximalCrossMatching X → ∀ side, s.SideRule side →
        s.AlgOneGuarantee X ∅ side (s.L + 13 / 17 * s.G - 8 * eta q * s.F)) ∧
    (∀ H π, s.ProjConsistent H π → ((s.JmissOf H).card : ℝ) ≤ eta q * s.F →
      ∀ X, s.IsMaximalCrossMatching X → ∀ side, s.SideRule side →
        s.AlgOneGuarantee X (s.JmissOf H) side (s.L + 13 / 17 * s.G - 8 * eta q * s.F)) := by
  refine ⟨?_, ?_⟩
  · intro π hπ X hX side hside
    refine T35.guarantee s hI hq hK hΔ hD₁ hD₂ X hX ∅ ?_ side hside ?_
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by unfold eta; positivity) (T35.F_nonneg s)
    · exact (lemma_2_2 hI s).1 π hπ _ (T35.coord_global s X ∅) (T35.coord_noncrossing s X hX ∅)
  · intro H π hπ hJ X hX side hside
    refine T35.guarantee s hI hq hK hΔ hD₁ hD₂ X hX _ hJ side hside ?_
    refine (lemma_2_2 hI s).2 H π hπ _ (T35.coord_global s X _) (T35.coord_noncrossing s X hX _) ?_
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    by_contra hc
    exact hj'.2.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'.1, hc⟩)
end


