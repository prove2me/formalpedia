-- Prove2me | solution 1 for AgainstProb.lemma_C_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:40:34.347793+00:00
-- url     : https://prove2.me/submissions/669644ec-c314-40ad-bae9-13b88038c949

import Mathlib
import Definitions.hex_5b.hex_53.Def_AgainstProb_GPT

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

open AgainstProb

namespace LemmaC11Aux

/-- The effects occurring in measurements of a system separate the points of `span S`. -/
lemma sep_span (A : GPTData) (hA : A.IsSystem) (hne : A.meas.Nonempty)
    (htom : A.TomComplete A.meas) (v : A.V) (hv : v ∈ Submodule.span ℝ A.S)
    (h0 : ∀ f ∈ A.meas, ∀ i, f.e i v = 0) : v = 0 := by
  obtain ⟨hconv, hunit, -, -, -⟩ := hA
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 hv
  have hu : ∀ s ∈ A.S, A.unit s = 1 := by
    intro s hs
    have : A.unit s ∈ A.unit '' A.S := ⟨s, hs, rfl⟩
    rw [hunit] at this; exact this
  obtain ⟨f₀, hf₀⟩ := hne
  have hlin : ∀ (e : Module.Dual ℝ A.V) (w : Fin n → ℝ),
      e (∑ i, w i • (g i : A.V)) = ∑ i, w i * e (g i) := by
    intro e w; simp [map_sum, map_smul]
  have hunitv : A.unit v = 0 := by
    rw [← hf₀.2, LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => h0 f₀ hf₀ i)
  set p : Fin n → ℝ := fun i => max (c i) 0 with hp
  set q : Fin n → ℝ := fun i => max (-c i) 0 with hq
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have hq0 : ∀ i, 0 ≤ q i := fun i => le_max_right _ _
  have hpq : ∀ i, c i = p i - q i := by
    intro i; simp only [hp, hq]
    rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  set P : A.V := ∑ i, p i • (g i : A.V) with hP
  set Q : A.V := ∑ i, q i • (g i : A.V) with hQ
  have hvPQ : v = P - Q := by
    rw [← hsum, hP, hQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hpq i, sub_smul]
  have hα : A.unit P = ∑ i, p i := by
    rw [hP, hlin]; simp [hu _ (g _).2]
  have hβ : A.unit Q = ∑ i, q i := by
    rw [hQ, hlin]; simp [hu _ (g _).2]
  have hαβ : ∑ i, p i = ∑ i, q i := by
    have := hunitv
    rw [hvPQ, map_sub, hα, hβ] at this
    linarith
  have hα0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp0 i)
  rcases hα0.lt_or_eq with hpos | hzero
  · set α := ∑ i, p i with hαdef
    have hσp : ∑ i, (p i / α) • (g i : A.V) ∈ A.S := by
      apply hconv.sum_mem
      · intro i _; exact div_nonneg (hp0 i) hpos.le
      · rw [← Finset.sum_div]; exact div_self hpos.ne'
      · intro i _; exact (g i).2
    have hσq : ∑ i, (q i / α) • (g i : A.V) ∈ A.S := by
      apply hconv.sum_mem
      · intro i _; exact div_nonneg (hq0 i) hpos.le
      · rw [← Finset.sum_div, ← hαβ]; exact div_self hpos.ne'
      · intro i _; exact (g i).2
    have hPσ : P = α • ∑ i, (p i / α) • (g i : A.V) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, mul_div_cancel₀ _ hpos.ne']
    have hQσ : Q = α • ∑ i, (q i / α) • (g i : A.V) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, mul_div_cancel₀ _ hpos.ne']
    have heq := htom _ hσp _ hσq (by
      intro f hf i
      have h1 := h0 f hf i
      rw [hvPQ, map_sub, hPσ, hQσ, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      have h2 : α * (f.e i (∑ i, (p i / α) • (g i : A.V)) -
          f.e i (∑ i, (q i / α) • (g i : A.V))) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hpos.ne'
      · linarith)
    rw [hvPQ, hPσ, hQσ, heq, sub_self]
  · have hp' : ∀ i, p i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp0 j)).1 hzero.symm i (Finset.mem_univ _)
    have hq' : ∀ i, q i = 0 := by
      intro i
      have hz : ∑ i, q i = 0 := by rw [← hαβ]; exact hzero.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq0 j)).1 hz i (Finset.mem_univ _)
    rw [hvPQ, hP, hQ]; simp [hp', hq']

end LemmaC11Aux

open LemmaC11Aux

theorem solution (X : GPTBipartite) (hX : X.IsCompositeOnStates)
    (hspan : X.AB.S ⊆ Submodule.span ℝ (Set.image2 (fun a b => X.ι a b) X.A.S X.B.S))
    (hA : X.A.meas.Nonempty ∧ X.A.TomComplete X.A.meas)
    (hB : X.B.meas.Nonempty ∧ X.B.TomComplete X.B.meas) :
    X.AB.TomComplete X.localMeas := by
  obtain ⟨hsA, hsB, -, -, hpeff⟩ := hX
  intro ω₁ hω₁ ω₂ hω₂ heq
  have hdiff : ω₁ - ω₂ ∈ Submodule.span ℝ (Set.image2 (fun a b => X.ι a b) X.A.S X.B.S) :=
    sub_mem (hspan hω₁) (hspan hω₂)
  obtain ⟨m, c, g, hsum⟩ := Submodule.mem_span_set'.1 hdiff
  have hg : ∀ k, ∃ a ∈ X.A.S, ∃ b ∈ X.B.S, X.ι a b = (g k : X.AB.V) := fun k => (g k).2
  choose a ha b hb hab using hg
  -- the local statistics of `ω₁ - ω₂` vanish
  have H : ∀ fa ∈ X.A.meas, ∀ i, ∀ fb ∈ X.B.meas, ∀ j,
      ∑ k, c k * (fa.e i (a k) * fb.e j (b k)) = 0 := by
    intro fa hfa i fb hfb j
    have hloc : X.prodFam fa fb ∈ X.localMeas := ⟨fa, hfa, fb, hfb, rfl⟩
    have h1 := heq _ hloc (finProdFinEquiv (i, j))
    simp only [GPTBipartite.prodFam, Equiv.symm_apply_apply] at h1
    have h2 : X.peff (fa.e i) (fb.e j) (ω₁ - ω₂) = 0 := by rw [map_sub, h1, sub_self]
    rw [← hsum, map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, ← hab k, (hpeff _ (hfa.1 i) _ (hfb.1 j)).2 _ (ha k) _ (hb k), smul_eq_mul]
  -- Step 1: contract the `B` factor with a measurement effect
  have H1 : ∀ fb ∈ X.B.meas, ∀ j, ∑ k, (c k * fb.e j (b k)) • a k = 0 := by
    intro fb hfb j
    apply sep_span X.A hsA hA.1 hA.2
    · exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (ha k)))
    · intro fa hfa i
      rw [map_sum, ← H fa hfa i fb hfb j]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul, smul_eq_mul]; ring
  -- Step 2: contract the `A` factor with an arbitrary linear functional
  have H2 : ∀ φ : Module.Dual ℝ X.A.V, ∑ k, (c k * φ (a k)) • b k = 0 := by
    intro φ
    apply sep_span X.B hsB hB.1 hB.2
    · exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hb k)))
    · intro fb hfb j
      have h := congrArg φ (H1 fb hfb j)
      rw [map_sum, map_zero] at h
      rw [map_sum, ← h]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  -- Step 3: expand the `A` factor in a basis
  have H3 : ∑ k, c k • X.ι (a k) (b k) = 0 := by
    classical
    let Bas := Module.Basis.ofVectorSpace ℝ X.A.V
    let s : Finset _ := Finset.univ.biUnion (fun k => (Bas.repr (a k)).support)
    have hexp : ∀ k, a k = ∑ j ∈ s, (Bas.coord j (a k)) • Bas j := by
      intro k
      have h1 : (Bas.repr (a k)).support ⊆ s :=
        Finset.subset_biUnion_of_mem (fun k => (Bas.repr (a k)).support) (Finset.mem_univ k)
      conv_lhs => rw [← Bas.linearCombination_repr (a k)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h1]
      · simp [Module.Basis.coord_apply]
      · intro i _; simp
    have e1 : ∀ k, c k • X.ι (a k) (b k) =
        ∑ j ∈ s, (c k * Bas.coord j (a k)) • X.ι (Bas j) (b k) := by
      intro k
      conv_lhs => rw [hexp k]
      rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul, LinearMap.smul_apply, smul_smul]
    have e2 : ∀ j, X.ι (Bas j) (∑ k, (c k * Bas.coord j (a k)) • b k) =
        ∑ k, (c k * Bas.coord j (a k)) • X.ι (Bas j) (b k) := by
      intro j
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul]
    calc ∑ k, c k • X.ι (a k) (b k)
        = ∑ k, ∑ j ∈ s, (c k * Bas.coord j (a k)) • X.ι (Bas j) (b k) :=
          Finset.sum_congr rfl (fun k _ => e1 k)
      _ = ∑ j ∈ s, ∑ k, (c k * Bas.coord j (a k)) • X.ι (Bas j) (b k) := Finset.sum_comm
      _ = ∑ j ∈ s, X.ι (Bas j) (∑ k, (c k * Bas.coord j (a k)) • b k) :=
          Finset.sum_congr rfl (fun j _ => (e2 j).symm)
      _ = 0 := Finset.sum_eq_zero (fun j _ => by rw [H2 (Bas.coord j), map_zero])
  apply sub_eq_zero.1
  rw [← hsum, ← H3]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hab k]
