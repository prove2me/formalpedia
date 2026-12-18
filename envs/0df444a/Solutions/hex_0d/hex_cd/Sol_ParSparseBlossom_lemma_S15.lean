-- Prove2me | solution 1 for ParSparseBlossom.lemma_S15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:07:18.79039+00:00
-- url     : https://prove2.me/submissions/6120978b-4de1-4521-8526-579a7b6743ac

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters
import Theorems.hex_16.hex_5c.Thm_ParSparseBlossom_proposition_S2
import Theorems.hex_62.hex_10.Thm_ParSparseBlossom_proposition_S12

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph

namespace LS13

lemma dle_mono {x : ℝ≥0∞} {r r' : ℝ} (h : DLE x r) (hr : r ≤ r') : DLE x r' :=
  ⟨h.1, h.2.trans hr⟩

lemma dle_tri {x y z : ℝ≥0∞} {r s : ℝ} (hxyz : x ≤ y + z) (hy : DLE y r) (hz : DLE z s) :
    DLE x (r + s) := by
  have hfin : y + z ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hy.1, hz.1⟩
  refine ⟨ne_top_of_le_ne_top hfin hxyz, ?_⟩
  calc x.toReal ≤ (y + z).toReal := ENNReal.toReal_mono hfin hxyz
    _ = y.toReal + z.toReal := ENNReal.toReal_add hy.1 hz.1
    _ ≤ r + s := add_le_add hy.2 hz.2

variable {V : Type*} (W : WGraph V) (d b : ℕ → ℝ)

lemma eIsol_succ (N : Set W.G.edgeSet) (j : ℕ) (hj : 1 ≤ j) :
    W.eIsol d b N (j + 1) = W.eIsol d b N j \
      {x | W.EIsolatedIn (W.eIsol d b N j) (d j / 2) (b j + d j / 2) x} := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rfl

lemma eIsol_mono {N N' : Set W.G.edgeSet} (h : N ⊆ N') : ∀ j, W.eIsol d b N j ⊆ W.eIsol d b N' j
  | 0 => h
  | 1 => h
  | (m + 2) => by
    intro x hx
    refine ⟨eIsol_mono h (m + 1) hx.1, ?_⟩
    intro hiso
    apply hx.2
    exact ⟨hx.1, fun e' he' => hiso.2 e' (eIsol_mono h (m + 1) he')⟩

lemma mem_succ_iff (N : Set W.G.edgeSet) (j : ℕ) (hj : 1 ≤ j) (e : W.G.edgeSet) :
    e ∈ W.eIsol d b N (j + 1) ↔ e ∈ W.eIsol d b N j ∧ ∃ e' ∈ W.eIsol d b N j,
      e' ∈ W.eball e (b j + d j / 2) ∧ e' ∉ W.eball e (d j / 2) := by
  rw [eIsol_succ W d b N j hj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    push Not at hc
    apply h2
    refine ⟨h1, fun e' he' => ?_⟩
    intro ⟨ha, hb⟩
    exact hb (hc e' he' ha)
  · rintro ⟨h1, e', he', ha, hb⟩
    refine ⟨h1, ?_⟩
    intro hiso
    exact hiso.2 e' he' ⟨ha, hb⟩

lemma exists_min [Finite W.G.edgeSet] (N : Set W.G.edgeSet) (k : ℕ) (e : W.G.edgeSet)
    (he : e ∈ W.eIsol d b N k) : ∃ N1 ⊆ N, N1 ∈ W.minimalConfigs d b k e := by
  obtain ⟨S0, hS0, hmin⟩ := WellFounded.has_min wellFounded_lt
    {S : Set W.G.edgeSet | S ⊆ N ∧ e ∈ W.eIsol d b S k} ⟨N, le_refl _, he⟩
  refine ⟨S0, hS0.1, hS0.2, fun N' hN' hN'e => ?_⟩
  exact hmin N' ⟨hN'.1.trans hS0.1, hN'e⟩ hN'

lemma ball_self (hpos : W.PosWeights) (e : W.G.edgeSet) (r : ℝ) (hr : 0 ≤ r) : e ∈ W.eball e r := by
  show DLE (W.edist e e) r
  rw [((proposition_S2 W hpos).1 e e).mpr rfl]
  exact ⟨ENNReal.zero_ne_top, by simpa using hr⟩

lemma part1 [Fintype V] (hpos : W.PosWeights) (hsc : ScaleSeq d b)
    (hsep : ∀ k, 1 ≤ k → 4 * b k + 3 * d k ≤ d (k + 1)) :
    ∀ k, 1 ≤ k → ∀ (e : W.G.edgeSet), ∀ N ∈ W.minimalConfigs d b k e,
      N ⊆ W.eball e (d k / 4) ∧ N.ncard = 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro e N hN
    have hNe : N = {e} := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx
        by_contra hxe
        apply hN.2 {e}
        · refine ⟨Set.singleton_subset_iff.mpr hN.1, fun h => hxe ?_⟩
          exact h hx
        · show e ∈ ({e} : Set W.G.edgeSet)
          rfl
      · rintro rfl
        exact hN.1
    rw [hNe]
    refine ⟨Set.singleton_subset_iff.mpr (ball_self W hpos e _ ?_), by simp⟩
    have := (hsc.2 1 le_rfl).1
    linarith
  | succ k hk ih =>
    intro e N hN
    have h1 := (mem_succ_iff W d b N k hk e).mp hN.1
    obtain ⟨he, e', he', hlink1, hlink2⟩ := h1
    obtain ⟨N1, hN1N, hN1⟩ := exists_min W d b N k e he
    obtain ⟨N2, hN2N, hN2⟩ := exists_min W d b N k e' he'
    have hU : N1 ∪ N2 = N := by
      by_contra hne
      have hss : N1 ∪ N2 ⊂ N := HasSubset.Subset.ssubset_of_ne (Set.union_subset hN1N hN2N) hne
      apply hN.2 (N1 ∪ N2) hss
      rw [mem_succ_iff W d b (N1 ∪ N2) k hk e]
      exact ⟨eIsol_mono W d b Set.subset_union_left k hN1.1,
        e', eIsol_mono W d b Set.subset_union_right k hN2.1, hlink1, hlink2⟩
    obtain ⟨ih1a, ih1b⟩ := ih e N1 hN1
    obtain ⟨ih2a, ih2b⟩ := ih e' N2 hN2
    have hS2 := proposition_S2 W hpos
    have hdk : 0 < d k := (hsc.2 k hk).1
    have hdmono : d k ≤ d (k + 1) := (hsc.1 k hk).1
    have hsepk := hsep k hk
    rw [← hU]
    constructor
    · intro x hx
      rcases hx with hx | hx
      · exact dle_mono (ih1a hx) (by linarith)
      · have hx2 : DLE (W.edist e' x) (d k / 4) := ih2a hx
        have hee : DLE (W.edist e e') (b k + d k / 2) := hlink1
        have := dle_tri (hS2.2.2 e e' x) hee hx2
        exact dle_mono this (by linarith)
    · have hdisj : Disjoint N1 N2 := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        apply hlink2
        have hA : DLE (W.edist e x) (d k / 4) := ih1a hx1
        have hB : DLE (W.edist x e') (d k / 4) := by
          rw [hS2.2.1 x e']
          exact ih2a hx2
        have := dle_tri (hS2.2.2 e x e') hA hB
        show DLE (W.edist e e') (d k / 2)
        exact dle_mono this (by linarith)
      rw [Set.ncard_union_eq hdisj (Set.toFinite N1) (Set.toFinite N2), ih1b, ih2b]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring

lemma decomp [Fintype V] (k : ℕ) (hk : 1 ≤ k) (e : W.G.edgeSet) (N : Set W.G.edgeSet)
    (hN : N ∈ W.minimalConfigs d b (k + 1) e) :
    ∃ e' ∈ W.eball e (b k + d k / 2), ∃ N1 ∈ W.minimalConfigs d b k e,
      ∃ N2 ∈ W.minimalConfigs d b k e', N = N1 ∪ N2 := by
  have h1 := (mem_succ_iff W d b N k hk e).mp hN.1
  obtain ⟨he, e', he', hlink1, hlink2⟩ := h1
  obtain ⟨N1, hN1N, hN1⟩ := exists_min W d b N k e he
  obtain ⟨N2, hN2N, hN2⟩ := exists_min W d b N k e' he'
  refine ⟨e', hlink1, N1, hN1, N2, hN2, ?_⟩
  by_contra hne
  have hss : N1 ∪ N2 ⊂ N :=
    HasSubset.Subset.ssubset_of_ne (Set.union_subset hN1N hN2N) (Ne.symm hne)
  apply hN.2 (N1 ∪ N2) hss
  rw [mem_succ_iff W d b (N1 ∪ N2) k hk e]
  exact ⟨eIsol_mono W d b Set.subset_union_left k hN1.1,
    e', eIsol_mono W d b Set.subset_union_right k hN2.1, hlink1, hlink2⟩

lemma M1_eq (e : W.G.edgeSet) : W.minimalConfigs d b 1 e = {{e}} := by
  ext N
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hN
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxe
      apply hN.2 {e}
      · refine ⟨Set.singleton_subset_iff.mpr hN.1, fun h => hxe ?_⟩
        exact h hx
      · show e ∈ ({e} : Set W.G.edgeSet)
        rfl
    · rintro rfl
      exact hN.1
  · rintro rfl
    refine ⟨rfl, fun N' hN' heN' => ?_⟩
    exact hN'.2 (Set.singleton_subset_iff.mpr heN')

lemma clusterProd_succ (A Λ Δ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    clusterProd A Λ Δ d b (k + 1) =
      (A * (1 + Λ * (b k + d k / 2)) ^ Δ) * (clusterProd A Λ Δ d b k) ^ 2 := by
  unfold clusterProd
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show m + 1 + 1 - 1 = m + 1 by omega, Finset.prod_range_succ', show m + 1 - 1 = m by omega,
    ← Finset.prod_pow]
  rw [mul_comm]
  congr 1
  all_goals first
    | simp; done
    | (refine Finset.prod_congr rfl (fun j hj => ?_)
       rw [show m + 1 + 1 - (j + 1) - 1 = m + 1 - j - 1 by omega, pow_succ, pow_mul])

lemma count_step [Fintype V] (k : ℕ) (hk : 1 ≤ k) (e : W.G.edgeSet) :
    (W.minimalConfigs d b (k + 1) e).ncard ≤
      ∑ e' ∈ (Set.toFinite (W.eball e (b k + d k / 2))).toFinset,
        (W.minimalConfigs d b k e).ncard * (W.minimalConfigs d b k e').ncard := by
  classical
  set B := (Set.toFinite (W.eball e (b k + d k / 2))).toFinset with hB
  have hsub : W.minimalConfigs d b (k + 1) e ⊆ ⋃ e' ∈ B,
      (fun p : Set W.G.edgeSet × Set W.G.edgeSet => p.1 ∪ p.2) ''
        (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e') := by
    intro N hN
    obtain ⟨e', he', N1, hN1, N2, hN2, rfl⟩ := decomp W d b k hk e N hN
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨e', by rw [hB, Set.Finite.mem_toFinset]; exact he', N1, N2, ⟨hN1, hN2⟩, rfl⟩
  calc (W.minimalConfigs d b (k + 1) e).ncard
      ≤ (⋃ e' ∈ B, (fun p : Set W.G.edgeSet × Set W.G.edgeSet => p.1 ∪ p.2) ''
          (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e')).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ∑ e' ∈ B, ((fun p : Set W.G.edgeSet × Set W.G.edgeSet => p.1 ∪ p.2) ''
          (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e')).ncard :=
        Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ e' ∈ B, (W.minimalConfigs d b k e ×ˢ W.minimalConfigs d b k e').ncard :=
        Finset.sum_le_sum (fun e' _ => Set.ncard_image_le (Set.toFinite _))
    _ = ∑ e' ∈ B, (W.minimalConfigs d b k e).ncard * (W.minimalConfigs d b k e').ncard := by
        simp only [Set.ncard_prod]

lemma part2 [Fintype V] (hpos : W.PosWeights) (hsc : ScaleSeq d b)
    (A Λ Δ : ℝ) (hloc : W.LocalityReal A Λ Δ) :
    ∀ k, 1 ≤ k → ∀ e : W.G.edgeSet,
      ((W.minimalConfigs d b k e).ncard : ℝ) ≤ clusterProd A Λ Δ d b k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro e
    rw [M1_eq W d b e, Set.ncard_singleton]
    unfold clusterProd
    simp
  | succ k hk ih =>
    intro e
    classical
    have hc := count_step W d b k hk e
    set B := (Set.toFinite (W.eball e (b k + d k / 2))).toFinset with hB
    have hc' : ((W.minimalConfigs d b (k + 1) e).ncard : ℝ) ≤
        ∑ e' ∈ B, ((W.minimalConfigs d b k e).ncard : ℝ) * ((W.minimalConfigs d b k e').ncard : ℝ) := by
      exact_mod_cast hc
    have hPk : 0 ≤ clusterProd A Λ Δ d b k := le_trans (Nat.cast_nonneg _) (ih e)
    have hR : 0 ≤ b k + d k / 2 := by
      have := hsc.2 k hk
      linarith
    have hBcard : (B.card : ℝ) ≤ A * (1 + Λ * (b k + d k / 2)) ^ Δ := by
      have h1 := hloc e (b k + d k / 2) hR
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h1
      exact h1
    calc ((W.minimalConfigs d b (k + 1) e).ncard : ℝ)
        ≤ ∑ e' ∈ B, ((W.minimalConfigs d b k e).ncard : ℝ) * ((W.minimalConfigs d b k e').ncard : ℝ) := hc'
      _ ≤ ∑ e' ∈ B, clusterProd A Λ Δ d b k * clusterProd A Λ Δ d b k :=
          Finset.sum_le_sum (fun e' _ => mul_le_mul (ih e) (ih e') (Nat.cast_nonneg _) hPk)
      _ = (B.card : ℝ) * (clusterProd A Λ Δ d b k) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, sq]
      _ ≤ (A * (1 + Λ * (b k + d k / 2)) ^ Δ) * (clusterProd A Λ Δ d b k) ^ 2 :=
          mul_le_mul_of_nonneg_right hBcard (sq_nonneg _)
      _ = clusterProd A Λ Δ d b (k + 1) := (clusterProd_succ d b A Λ Δ k hk).symm

end LS13

theorem solution {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (μ : PMF (Set W.G.edgeSet)) (pt : ℝ) (hμ : W.HasEdgeRate μ pt) (A Λ Δ : ℝ)
    (hloc : W.LocalityReal A Λ Δ) (dE bE : ℕ → ℝ) (hsc : ScaleSeq dE bE)
    (hsep : ∀ k, 1 ≤ k → 4 * bE k + 3 * dE k ≤ dE (k + 1)) :
    ∀ k, 1 ≤ k → ∀ e : W.G.edgeSet,
      μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k} ≤
        ENNReal.ofReal (pt ^ (2 ^ (k - 1)) * clusterProd A Λ Δ dE bE k) := by
  classical
  intro k hk e
  set M := W.minimalConfigs dE bE k e with hM
  set Mf := (Set.toFinite M).toFinset with hMf
  have hsub : {N | e ∈ W.eResid dE bE N k} ⊆ ⋃ N' ∈ Mf, {N : Set W.G.edgeSet | N' ⊆ N} := by
    intro N hN
    have h1 : e ∈ W.eIsol dE bE N k := proposition_S12 W hpos dE bE hsc N k hN
    obtain ⟨N1, hN1N, hN1⟩ := LS13.exists_min W dE bE N k e h1
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨N1, by rw [hMf, Set.Finite.mem_toFinset]; exact hN1, hN1N⟩
  have hsize : ∀ N' ∈ Mf, N'.ncard = 2 ^ (k - 1) := by
    intro N' hN'
    rw [hMf, Set.Finite.mem_toFinset] at hN'
    exact (LS13.part1 W dE bE hpos hsc hsep k hk e N' hN').2
  have hcount : ((Mf.card : ℕ) : ℝ) ≤ clusterProd A Λ Δ dE bE k := by
    have := LS13.part2 W dE bE hpos hsc A Λ Δ hloc k hk e
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at this
    exact this
  calc μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k}
      ≤ μ.toOuterMeasure (⋃ N' ∈ Mf, {N : Set W.G.edgeSet | N' ⊆ N}) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ N' ∈ Mf, μ.toOuterMeasure {N : Set W.G.edgeSet | N' ⊆ N} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ N' ∈ Mf, ENNReal.ofReal (pt ^ (2 ^ (k - 1))) := by
        apply Finset.sum_le_sum
        intro N' hN'
        have := hμ N'
        rw [hsize N' hN'] at this
        exact this
    _ = (Mf.card : ℝ≥0∞) * ENNReal.ofReal (pt ^ (2 ^ (k - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (pt ^ (2 ^ (k - 1)) * clusterProd A Λ Δ dE bE k) := by
        rcases le_or_gt 0 (pt ^ (2 ^ (k - 1))) with hx | hx
        · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hcount hx
        · rw [ENNReal.ofReal_of_nonpos hx.le, mul_zero]
          exact bot_le
