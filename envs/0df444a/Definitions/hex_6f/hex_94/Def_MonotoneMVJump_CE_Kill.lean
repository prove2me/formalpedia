-- Prove2me | Definitions.hex_6f.hex_94.Def_MonotoneMVJump_CE_Kill
-- name    : MonotoneMVJump_CE_Kill
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:58:42.378384+00:00
-- url     : https://prove2.me/theorems/6f9486d7-7d4a-57fe-9293-7ffe206e5c94
-- title:
--   Jumps of the wealth are bounded by its running maximum
-- statement:
--   Let $X$ satisfy, at every rational time $s\in[0,1]$, $X_s=x-(1+m_1)\int_0^s\pi_u\,du+\sum_{\text{atoms }(u,p),\ 0<u\le s}\pi_u|p|$, with $\pi(\cdot,\omega)$ integrable on $[0,1]$ and atoms at distinct times. Then for every atom $(u,p)$ with $0<u\le1$,
--   $$(\pi_u\,p)^2\le4\sup_{0\le s\le1}|X_s|^2 .$$
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_54.hex_ab.Def_MonotoneMVJump_CE_DD

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

lemma exists_sep (F : Finset (ℝ≥0 × ℝ)) (q : ℝ≥0 × ℝ) (hF : ∀ q' ∈ F, q' ≠ q → q'.1 ≠ q.1) :
    ∃ δ > 0, ∀ q' ∈ F, q' ≠ q → δ ≤ |(q'.1 : ℝ) - q.1| := by
  classical
  set T := (F.erase q).image (fun q' => |(q'.1 : ℝ) - q.1|) with hTdef
  have hT : ∀ t ∈ T, 0 < t := by
    intro t ht
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hq'
    exact abs_pos.2 (sub_ne_zero.2 (fun h => hF q' hmem hne (NNReal.coe_injective h)))
  by_cases hne : T.Nonempty
  · refine ⟨T.min' hne, hT _ (Finset.min'_mem T hne), fun q' hq' hne' => ?_⟩
    exact Finset.min'_le T _ (Finset.mem_image.2 ⟨q', Finset.mem_erase.2 ⟨hne', hq'⟩, rfl⟩)
  · exact ⟨1, one_pos, fun q' hq' hne' => absurd
      ⟨_, Finset.mem_image.2 ⟨q', Finset.mem_erase.2 ⟨hne', hq'⟩, rfl⟩⟩ hne⟩

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)

omit [MeasurableSpace Ωp] in
lemma N00_noTie (ω : Ω0 Ωp) {q q' : ℝ≥0 × ℝ} (hq : q ∈ N00 K X ω) (hq' : q' ∈ N00 K X ω)
    (h : q.1 = q'.1) : q = q' := by
  obtain ⟨i, ⟨hi, hg⟩, rfl⟩ := hq
  obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hq'
  by_cases hij : i = j
  · rw [hij]
  · exact absurd h (hg.1 i j hij hi hj)

/-- the path-wise wealth of a strategy in the counterexample market -/
noncomputable def Rep (x : ℝ) (π : ℝ≥0 → Ω0 Ωp → ℝ) (s : ℝ≥0) (ω : Ω0 Ωp) : ℝ :=
  x - (1 + m1) * (∫ u in (0 : ℝ)..(s : ℝ), π u.toNNReal ω) +
    ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω s, π q.1 ω * |q.2|

/-- the jump of the wealth at an atom is bounded by twice its running maximum -/
lemma jump_bound (x : ℝ) (π Y : ℝ≥0 → Ω0 Ωp → ℝ) (ω : Ω0 Ωp)
    (hrep : ∀ r : ℚ, (r : ℝ).toNNReal ≤ 1 → Y (r : ℝ).toNNReal ω = Rep K X x π (r : ℝ).toNNReal ω)
    (hint : IntegrableOn (fun u : ℝ => π u.toNNReal ω) (Set.Icc 0 1))
    {q : ℝ≥0 × ℝ} (hq : q ∈ N00 K X ω) (hq0 : 0 < q.1) (hq1 : q.1 ≤ 1) :
    ENNReal.ofReal ((π q.1 ω * q.2) ^ 2) ≤ 4 * (M0 μp K X).supSq 0 Y ω := by
  by_cases hS : (M0 μp K X).supSq 0 Y ω = ⊤
  · rw [hS, ENNReal.mul_top (by norm_num)]; exact le_top
  set M := ((M0 μp K X).supSq 0 Y ω).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hY : ∀ v : ℝ≥0, v ≤ 1 → |Y v ω| ≤ Real.sqrt M := by
    intro v hv
    have h1 : ‖Y v ω‖ₑ ^ 2 ≤ (M0 μp K X).supSq 0 Y ω :=
      le_iSup₂ (f := fun (s : ℝ≥0) (_ : 0 ≤ s ∧ s ≤ (M0 μp K X).T) => ‖Y s ω‖ₑ ^ 2) v
        ⟨zero_le, hv⟩
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_le_iff_le_toReal hS, sq_abs] at h1
    exact Real.abs_le_sqrt h1
  have hq2 : 0 < q.2 := by
    obtain ⟨j, hj⟩ := N00_mark K X ω q hq
    rw [← hj]; exact d_pos j
  have key : |π q.1 ω * q.2| ≤ 2 * Real.sqrt M := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hc : (0 : ℝ) < 1 + m1 := by have := m1_nonneg; linarith
    have hFc : ContinuousOn (fun v : ℝ => ∫ u in (0 : ℝ)..v, π u.toNNReal ω) (Set.Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
        (b := 1) (f := fun u : ℝ => π u.toNNReal ω) (by rwa [Set.uIcc_of_le zero_le_one])
      rwa [Set.uIcc_of_le zero_le_one] at this
    obtain ⟨δ', hδ', hδ'F⟩ := Metric.continuousWithinAt_iff.1
      (hFc (q.1 : ℝ) ⟨q.1.2, by exact_mod_cast hq1⟩) (ε / (2 * (1 + m1))) (by positivity)
    obtain ⟨δ, hδ, hδF⟩ := exists_sep (Fs (N00 K X) (hfin00 K X) ω 1) q
      (fun q' hq' hne h => hne (N00_noTie K X ω ((mem_Fs _ _).1 hq').1 hq h))
    have hη0 : 0 < min δ δ' := lt_min hδ hδ'
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 ((q.1 : ℝ) - min δ δ') < q.1 from
      max_lt (by exact_mod_cast hq0) (by linarith))
    obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℚ, (q.1 : ℝ) ≤ s ∧ (s : ℝ) ≤ 1 ∧
        (s : ℝ) < q.1 + min δ δ' := by
      rcases eq_or_lt_of_le (show (q.1 : ℝ) ≤ 1 by exact_mod_cast hq1) with h | h
      · exact ⟨1, by rw [h]; simp, by simp, by push_cast; linarith⟩
      · obtain ⟨s, h1, h2⟩ := exists_rat_btwn
          (show (q.1 : ℝ) < min 1 (q.1 + min δ δ') from lt_min h (by linarith))
        exact ⟨s, h1.le, (h2.trans_le (min_le_left _ _)).le, h2.trans_le (min_le_right _ _)⟩
    have hrm : (q.1 : ℝ) - min δ δ' < r := lt_of_le_of_lt (le_max_right _ _) hr1
    have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr1
    have hs0 : (0 : ℝ) ≤ s := le_trans q.1.2 hs1
    have hr' : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0.le
    have hs' : (((s : ℝ).toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs0
    have hs'1 : (s : ℝ).toNNReal ≤ 1 := by rw [← NNReal.coe_le_coe, hs', NNReal.coe_one]; exact hs2
    have hr'1 : (r : ℝ).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, hr']
      have : (q.1 : ℝ) ≤ 1 := by exact_mod_cast hq1
      push_cast; linarith
    have hins : Fs (N00 K X) (hfin00 K X) ω (s : ℝ).toNNReal =
        insert q (Fs (N00 K X) (hfin00 K X) ω (r : ℝ).toNNReal) := by
      ext q'
      simp only [Finset.mem_insert, mem_Fs]
      constructor
      · rintro ⟨hN, h0, hle⟩
        by_cases hlr : q'.1 ≤ (r : ℝ).toNNReal
        · exact Or.inr ⟨hN, h0, hlr⟩
        · left
          by_contra hne
          have hmem : q' ∈ Fs (N00 K X) (hfin00 K X) ω 1 :=
            (mem_Fs _ _).2 ⟨hN, h0, hle.trans hs'1⟩
          have hsep := hδF q' hmem hne
          have a1 : (r : ℝ) < q'.1 := by
            have := not_le.1 hlr; rw [← hr']; exact_mod_cast this
          have a2 : (q'.1 : ℝ) ≤ s := by rw [← hs']; exact_mod_cast hle
          have : |(q'.1 : ℝ) - q.1| < min δ δ' := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          linarith [min_le_left δ δ']
      · rintro (rfl | ⟨hN, h0, hle⟩)
        · exact ⟨hq, hq0, by rw [← NNReal.coe_le_coe, hs']; exact hs1⟩
        · refine ⟨hN, h0, hle.trans ?_⟩
          rw [← NNReal.coe_le_coe, hr', hs']; linarith
    have hnot : q ∉ Fs (N00 K X) (hfin00 K X) ω (r : ℝ).toNNReal := by
      rw [mem_Fs]; rintro ⟨_, _, h⟩
      have : (q.1 : ℝ) ≤ r := by rw [← hr']; exact_mod_cast h
      linarith
    have hdiff : Y (s : ℝ).toNNReal ω - Y (r : ℝ).toNNReal ω =
        -(1 + m1) * ((∫ u in (0 : ℝ)..(s : ℝ), π u.toNNReal ω) -
          ∫ u in (0 : ℝ)..(r : ℝ), π u.toNNReal ω) + π q.1 ω * |q.2| := by
      rw [hrep s hs'1, hrep r hr'1, Rep, Rep, hins, Finset.sum_insert hnot, hr', hs']; ring
    have hds := hδ'F (x := (s : ℝ)) ⟨hs0, hs2⟩
      (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [min_le_right δ δ'])
    have hdr := hδ'F (x := (r : ℝ)) ⟨hr0.le, by
        have : (q.1 : ℝ) ≤ 1 := by exact_mod_cast hq1
        linarith⟩
      (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [min_le_right δ δ'])
    simp only [Real.dist_eq] at hds hdr
    have hYs := hY _ hs'1
    have hYr := hY _ hr'1
    have habs : |π q.1 ω * q.2| = |Y (s : ℝ).toNNReal ω - Y (r : ℝ).toNNReal ω +
        (1 + m1) * ((∫ u in (0 : ℝ)..(s : ℝ), π u.toNNReal ω) -
          ∫ u in (0 : ℝ)..(r : ℝ), π u.toNNReal ω)| := by
      rw [hdiff, abs_of_pos hq2]; ring_nf
    rw [habs]
    have hF2 : |(∫ u in (0 : ℝ)..(s : ℝ), π u.toNNReal ω) -
        ∫ u in (0 : ℝ)..(r : ℝ), π u.toNNReal ω| < ε / (1 + m1) := by
      have := abs_sub_le (∫ u in (0 : ℝ)..(s : ℝ), π u.toNNReal ω)
        (∫ u in (0 : ℝ)..(q.1 : ℝ), π u.toNNReal ω) (∫ u in (0 : ℝ)..(r : ℝ), π u.toNNReal ω)
      rw [abs_sub_comm (∫ u in (0 : ℝ)..(q.1 : ℝ), π u.toNNReal ω)] at this
      have e : ε / (1 + m1) = ε / (2 * (1 + m1)) + ε / (2 * (1 + m1)) := by field_simp; ring
      linarith
    calc |Y (s : ℝ).toNNReal ω - Y (r : ℝ).toNNReal ω + (1 + m1) *
          ((∫ u in (0 : ℝ)..(s : ℝ), π u.toNNReal ω) - ∫ u in (0 : ℝ)..(r : ℝ), π u.toNNReal ω)|
        ≤ |Y (s : ℝ).toNNReal ω| + |Y (r : ℝ).toNNReal ω| + (1 + m1) *
          |(∫ u in (0 : ℝ)..(s : ℝ), π u.toNNReal ω) - ∫ u in (0 : ℝ)..(r : ℝ), π u.toNNReal ω| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hc]
          linarith [abs_sub (Y (s : ℝ).toNNReal ω) (Y (r : ℝ).toNNReal ω)]
      _ < 2 * Real.sqrt M + ε := by
          have := mul_lt_mul_of_pos_left hF2 hc
          rw [mul_div_cancel₀ _ hc.ne'] at this
          linarith
  have h4 : (π q.1 ω * q.2) ^ 2 ≤ 4 * M := by
    have := pow_le_pow_left₀ (abs_nonneg _) key 2
    have e : (2 * Real.sqrt M) ^ 2 = 4 * M := by rw [mul_pow, Real.sq_sqrt hM0]; ring
    rw [sq_abs, e] at this
    exact this
  calc ENNReal.ofReal ((π q.1 ω * q.2) ^ 2) ≤ ENNReal.ofReal (4 * M) := ENNReal.ofReal_le_ofReal h4
    _ = 4 * (M0 μp K X).supSq 0 Y ω := by
      rw [ENNReal.ofReal_mul (by norm_num), hM, ENNReal.ofReal_toReal hS]; simp

end MonotoneMVJump.Compare.CE


