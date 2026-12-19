-- Prove2me | solution 1 for SelDisclosure.theorem_14_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:32.081605+00:00
-- url     : https://prove2.me/submissions/15bbd982-52d6-4aba-b2fc-389cb9777a2f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame
import Theorems.hex_4a.hex_18.Thm_SelDisclosure_outcome_continuous_v2
import Theorems.hex_8c.hex_99.Thm_SelDisclosure_theorem_14_lower
import Theorems.hex_33.hex_7a.Thm_SelDisclosure_theorem_14_upper

open MeasureTheory ProbabilityTheory Filter Topology

namespace T14Red
open SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

lemma zero_mem (N : ℕ) : (0 : D → ℕ) ∈ countTypes D N := by
  simp [countTypes, Fintype.mem_piFinset]

/-- The extended outcome of `𝒢_N` is monotone along a ray. -/
lemma finOutcome_mono (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ) (j : Fin J)
    {μ μ' : ℝ} (h0 : 0 ≤ μ) (hle : μ ≤ μ') :
    finOutcome G N β (dataset G (μ, j)) ≤ finOutcome G N β (dataset G (μ', j)) := by
  unfold finOutcome
  apply csSup_le_csSup
  · apply Set.Finite.bddAbove
    apply Set.Finite.image
    exact (countTypes D N).finite_toSet.subset fun c hc => hc.1
  · refine ⟨_, ⟨0, ⟨zero_mem N, fun d => ?_⟩, rfl⟩⟩
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div, dataset]
    exact mul_nonneg h0 (G.f_nonneg j d)
  · apply Set.image_mono
    rintro c ⟨hc, hcd⟩
    refine ⟨hc, fun d => (hcd d).trans ?_⟩
    simp only [dataset]
    exact mul_le_mul_of_nonneg_right hle (G.f_nonneg j d)

end T14Red

open SelDisclosure in
theorem solution {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hGNpos : ∀ N, 1 ≤ N → ∀ n ≤ N, 0 < GN N n)
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β) :
    ∀ a : ℝ, 0 < a → TendstoUniformlyOn (fun N (t : ℝ × Fin J) => finOutcome G N (βN N) (dataset G t))
      (fun t => outcomeAt G β (dataset G t)) atTop {t | t.1 ∈ Set.Icc a 1} := by
  intro a ha
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases ha1 : 1 < a
  · refine Eventually.of_forall fun N t ht => absurd (ht.1.trans ht.2) (not_le.mpr ha1)
  rw [not_lt] at ha1
  -- a common modulus of uniform continuity
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ ∀ j, ∀ x ∈ Set.Icc a 1, ∀ y ∈ Set.Icc a 1,
      dist x y < δ → dist (uhat G β j x) (uhat G β j y) < ε / 2 := by
    have h0 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
    refine h0.and ?_
    rw [Filter.eventually_all]
    intro j
    have hc : ContinuousOn (uhat G β j) (Set.Icc a 1) :=
      (outcome_continuous_v2 G hG hreg σ β hσ j).mono fun x hx => ⟨ha.trans_le hx.1, hx.2⟩
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε / 2) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' x hx y hy hxy
    exact hδu x hx y hy (hxy.trans hδ'.2)
  obtain ⟨δ, hδ, hδu⟩ := hev.exists
  -- the grid
  set K : ℕ := ⌈(1 - a) / δ⌉₊ + 1 with hK
  have hK0 : (0:ℝ) < K := by positivity
  set h : ℝ := (1 - a) / K with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hK0.le
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hK0]
    have := Nat.le_ceil ((1 - a) / δ)
    rw [div_le_iff₀ hδ] at this
    have : (K:ℝ) = ⌈(1 - a) / δ⌉₊ + 1 := by rw [hK]; push_cast; ring
    nlinarith
  let p : ℕ → ℝ := fun i => a + i * h
  have hpK : p K = 1 := by
    simp only [p, hh]; field_simp; ring
  have hp_mem : ∀ i ≤ K, p i ∈ Set.Icc a 1 := by
    intro i hi
    refine ⟨by simp only [p]; nlinarith, ?_⟩
    rw [← hpK]; simp only [p]
    have : (i:ℝ) ≤ K := by exact_mod_cast hi
    nlinarith
  -- pointwise convergence at the grid points
  have hgrid : ∀ᶠ N in atTop, ∀ i ∈ Finset.range (K + 1), ∀ j : Fin J,
      uhat G β j (p i) - ε / 2 < finOutcome G N (βN N) (dataset G (p i, j)) ∧
      finOutcome G N (βN N) (dataset G (p i, j)) < uhat G β j (p i) + ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all]
    intro j
    have hi' := hp_mem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have ht : (p i, j).1 ∈ Set.Ioc (0:ℝ) 1 := ⟨ha.trans_le hi'.1, hi'.2⟩
    exact (theorem_14_lower G hG hreg GN hGN hGNpos hlim σN βN hTL σ β hσ (p i, j) ht (ε / 2)
      (by linarith)).and
      (theorem_14_upper G hG hreg GN hGN hGNpos hlim σN βN hTL σ β hσ (p i, j) ht (ε / 2)
      (by linarith))
  filter_upwards [hgrid] with N hN
  rintro ⟨μ, j⟩ ⟨hμa, hμ1⟩
  -- bracket `μ` between two grid points
  obtain ⟨i, i', hiK, hi'K, hpi, hpi', hd1, hd2⟩ : ∃ i i' : ℕ, i ≤ K ∧ i' ≤ K ∧ p i ≤ μ ∧
      μ ≤ p i' ∧ μ - p i < δ ∧ p i' - μ < δ := by
    rcases hh0.eq_or_lt with h0 | h0
    · -- `a = 1`
      have ha' : a = 1 := by
        have : (1 - a) = h * K := by rw [hh]; field_simp
        rw [← h0] at this; linarith
      refine ⟨0, 0, Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, ?_⟩ <;> simp only [p] <;>
        simp <;> linarith
    · set i := ⌊(μ - a) / h⌋₊ with hi
      have hfl := Nat.floor_le (div_nonneg (by linarith : 0 ≤ μ - a) h0.le)
      have hlt := Nat.lt_floor_add_one ((μ - a) / h)
      rw [← hi] at hfl hlt
      rw [le_div_iff₀ h0] at hfl
      rw [div_lt_iff₀ h0] at hlt
      have hiK : i ≤ K := by
        have : (i:ℝ) * h ≤ K * h := by
          have : (K:ℝ) * h = 1 - a := by rw [hh]; field_simp
          linarith
        exact_mod_cast le_of_mul_le_mul_right this h0
      rcases hiK.lt_or_eq with hiK' | hiK'
      · refine ⟨i, i + 1, hiK, hiK', ?_, ?_, ?_, ?_⟩ <;> simp only [p] <;> push_cast <;>
          nlinarith
      · refine ⟨i, i, hiK, hiK, ?_, ?_, ?_, ?_⟩
        · simp only [p]; linarith
        · rw [hiK', hpK]; exact hμ1
        · simp only [p]; linarith
        · have hKh : (K:ℝ) * h = 1 - a := by rw [hh]; field_simp
          have : (i:ℝ) = K := by exact_mod_cast hiK'
          rw [hiK', hpK]; rw [this] at hfl; linarith
  have hmem : μ ∈ Set.Icc a 1 := ⟨hμa, hμ1⟩
  obtain ⟨hl, -⟩ := hN i (Finset.mem_range.mpr (Nat.lt_succ_of_le hiK)) j
  obtain ⟨-, hu⟩ := hN i' (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'K)) j
  have h1 := hδu j μ hmem (p i) (hp_mem i hiK)
    (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact hd1)
  have h2 := hδu j μ hmem (p i') (hp_mem i' hi'K)
    (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
  rw [Real.dist_eq] at h1 h2
  have m1 := T14Red.finOutcome_mono G N (βN N) j ((ha.le.trans (hp_mem i hiK).1)) hpi
  have m2 := T14Red.finOutcome_mono G N (βN N) j (ha.le.trans hμa) hpi'
  have e1 := (abs_lt.mp h1)
  have e2 := (abs_lt.mp h2)
  unfold uhat at hl hu e1 e2
  simp only at *
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
