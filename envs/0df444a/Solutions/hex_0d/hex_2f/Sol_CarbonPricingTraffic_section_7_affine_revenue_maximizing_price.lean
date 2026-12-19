-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_revenue_maximizing_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:53:42.596667+00:00
-- url     : https://prove2.me/submissions/9e50df14-048d-4434-9a40-8c8afe9c0c89

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_7f.hex_99.Thm_CarbonPricingTraffic_section_7_affine_curve_constant_tail
import Theorems.hex_8c.hex_fe.Thm_CarbonPricingTraffic_section_7_affine_curve_lipschitz

namespace CarbonPricingTraffic.REV

lemma G1_affine (N : Inst) (g0 : N.Path → ℝ) (x : ℝ → N.Flow) (I : Set ℝ)
    (h : AffineOnSet x I) : ∃ c d : ℝ, ∀ s ∈ I, N.G1 g0 (x s) = c + s * d := by
  obtain ⟨α, β, hαβ⟩ := h
  refine ⟨∑ p, g0 p * α p, ∑ p, g0 p * β p, fun s hs => ?_⟩
  rw [hαβ s hs]
  simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- An interior maximum of `c s + d s²` on an open interval is a critical point with `d ≤ 0`. -/
lemma interior_max (c d a b l : ℝ) (ha : a < l) (hb : l < b)
    (hmax : ∀ s, a < s → s < b → c * s + d * s ^ 2 ≤ c * l + d * l ^ 2) :
    c + 2 * d * l = 0 ∧ d ≤ 0 := by
  set η := min (l - a) (b - l) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηa : η ≤ l - a := min_le_left _ _
  have hηb : η ≤ b - l := min_le_right _ _
  have key : ∀ h : ℝ, |h| < η → h * (c + 2 * d * l) + d * h ^ 2 ≤ 0 := by
    intro h hh
    have h1 := (abs_lt.mp hh).1
    have h2 := (abs_lt.mp hh).2
    have := hmax (l + h) (by linarith) (by linarith)
    nlinarith
  set D := c + 2 * d * l with hD
  have hD : D = 0 := by
    by_contra hne
    set K := |d| + 1 with hK
    have hK0 : 0 < K := by positivity
    have hdK : |d| ≤ K := by linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · set h := -min (η / 2) (-D / (2 * K)) with hh
      have hm0 : 0 < min (η / 2) (-D / (2 * K)) := lt_min (by linarith) (by
        apply div_pos (by linarith) (by linarith))
      have hm1 : min (η / 2) (-D / (2 * K)) ≤ η / 2 := min_le_left _ _
      have hm2 : min (η / 2) (-D / (2 * K)) ≤ -D / (2 * K) := min_le_right _ _
      have habs : |h| < η := by
        rw [hh, abs_neg, abs_of_pos hm0]; linarith
      have := key h habs
      set m := min (η / 2) (-D / (2 * K))
      have hm2' : m * (2 * K) ≤ -D := by rwa [le_div_iff₀ (by linarith)] at hm2
      have hdm : -(|d| * m ^ 2) ≤ d * m ^ 2 := by
        have := neg_abs_le d
        nlinarith [sq_nonneg m]
      have hdm2 : |d| * m ^ 2 ≤ K * m ^ 2 := mul_le_mul_of_nonneg_right hdK (sq_nonneg m)
      have hmm : m * (m * (2 * K)) ≤ m * (-D) := mul_le_mul_of_nonneg_left hm2' hm0.le
      have hKm : 0 < K * m ^ 2 := by positivity
      rw [hh] at this
      nlinarith
    · set m := min (η / 2) (D / (2 * K)) with hmdef
      have hm0 : 0 < m := lt_min (by linarith) (by apply div_pos hpos (by linarith))
      have hm1 : m ≤ η / 2 := min_le_left _ _
      have hm2 : m ≤ D / (2 * K) := min_le_right _ _
      have habs : |m| < η := by rw [abs_of_pos hm0]; linarith
      have := key m habs
      have hm2' : m * (2 * K) ≤ D := by rwa [le_div_iff₀ (by linarith)] at hm2
      have hdm : -(|d| * m ^ 2) ≤ d * m ^ 2 := by
        have := neg_abs_le d
        nlinarith [sq_nonneg m]
      have hdm2 : |d| * m ^ 2 ≤ K * m ^ 2 := mul_le_mul_of_nonneg_right hdK (sq_nonneg m)
      have hmm : m * (m * (2 * K)) ≤ m * D := mul_le_mul_of_nonneg_left hm2' hm0.le
      have hKm : 0 < K * m ^ 2 := by positivity
      nlinarith
  refine ⟨hD, ?_⟩
  have := key (η / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [hD, mul_zero, zero_add] at this
  by_contra hd
  push Not at hd
  have : 0 < d * (η / 2) ^ 2 := mul_pos hd (by positivity)
  linarith

end CarbonPricingTraffic.REV

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q)
    (hG0 : ∀ y ∈ N.feasible, 0 ≤ N.G1 g0 y) (hGz : ∃ y ∈ N.feasible, N.G1 g0 y = 0) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        (∀ l, t (Fin.last n) ≤ l → xf l = xf (t (Fin.last n))) ∧
        ∃ lR : ℝ, 0 ≤ lR ∧ lR ≤ t (Fin.last n) ∧
          (∀ l, 0 ≤ l → l * N.G1 g0 (xf l) ≤ lR * N.G1 g0 (xf lR)) ∧
          ((∃ k : Fin (n + 1), lR = t k) ∨
            ∃ k : Fin n, t k.castSucc < lR ∧ lR < t k.succ ∧ ∃ r₁ r₂ : ℝ, r₂ < 0 ∧
              (∀ s ∈ Set.Icc (t k.castSucc) (t k.succ), s * N.G1 g0 (xf s) = r₁ * s + r₂ * s ^ 2) ∧
              lR = -r₁ / (2 * r₂)) := by
  intro τ
  obtain ⟨xf, hu, n, hn, t, ht0, htm, hpc, htail, hminG, -⟩ :=
    section_7_affine_curve_constant_tail N A b g0 hA
  obtain ⟨-, -, -, xf', hxc', hu'⟩ := section_7_affine_curve_lipschitz N A b g0 hA
  have hxx : xf' = xf := by
    funext l
    exact (hu l (xf' l)).mp ((hu' l (xf' l)).mpr rfl)
  have hxc : Continuous xf := hxx ▸ hxc'
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  set a := t (Fin.last n) with ha
  have ha0 : 0 ≤ a := by rw [ha, ← ht0]; exact htm.monotone (Fin.zero_le _)
  set R : ℝ → ℝ := fun l => l * N.G1 g0 (xf l) with hR
  have hRc : Continuous R := by
    have : Continuous (fun x : N.Flow => N.G1 g0 x) := by
      unfold Inst.G1
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p)
    exact continuous_id.mul (this.comp hxc)
  -- emission zero on the tail
  have hGa : N.G1 g0 (xf a) = 0 := by
    obtain ⟨y, hy, hy0⟩ := hGz
    exact le_antisymm (hy0 ▸ hminG y hy) (hG0 _ (hmem a).1)
  have hRtail : ∀ l, a ≤ l → R l = 0 := by
    intro l hl; show l * N.G1 g0 (xf l) = 0; rw [htail l hl, hGa, mul_zero]
  -- a maximizer on [0, a]
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha0)
    hRc.continuousOn
  have hglob : ∀ l, 0 ≤ l → R l ≤ R m := by
    intro l hl
    by_cases hla : l ≤ a
    · exact hmax ⟨hl, hla⟩
    · push Not at hla
      rw [hRtail l hla.le]
      have : R 0 ≤ R m := hmax (show (0:ℝ) ∈ Set.Icc 0 a from ⟨le_rfl, ha0⟩)
      have h0 : R 0 = 0 := by show 0 * _ = 0; ring
      linarith
  have hpiece : ∀ k : Fin n, ∃ c d : ℝ, ∀ s ∈ Set.Icc (t k.castSucc) (t k.succ),
      R s = c * s + d * s ^ 2 := by
    intro k
    obtain ⟨c, d, hcd⟩ := REV.G1_affine N g0 xf _ (hpc k)
    exact ⟨c, d, fun s hs => by show s * N.G1 g0 (xf s) = _; rw [hcd s hs]; ring⟩
  refine ⟨xf, hu, n, hn, t, ht0, htm, hpc, htail, ?_⟩
  by_cases hrange : ∃ k : Fin (n + 1), m = t k
  · exact ⟨m, hm.1, hm.2, hglob, Or.inl hrange⟩
  push Not at hrange
  -- `m` lies strictly inside a bounded piece
  have hm0 : 0 < m := lt_of_le_of_ne hm.1 (fun h => hrange 0 (by rw [← h, ht0]))
  have hma : m < a := lt_of_le_of_ne hm.2 (fun h => hrange (Fin.last n) h)
  classical
  set J := Finset.univ.filter (fun j : Fin (n + 1) => t j < m) with hJ
  have hJne : J.Nonempty := ⟨0, by simp [hJ, ht0, hm0]⟩
  set j := J.max' hJne with hj
  have hjJ : t j < m := by
    have := J.max'_mem hJne
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hjmax : ∀ i, t i < m → i ≤ j := fun i hi => J.le_max' i (by simp [hJ, hi])
  have hjl : j ≠ Fin.last n := fun h => by rw [h] at hjJ; linarith
  have hjlt : j.val < n := by
    have := j.isLt
    have : j.val ≠ n := fun h => hjl (Fin.ext (by simp [h]))
    omega
  set k : Fin n := ⟨j.val, hjlt⟩ with hk
  have hkc : k.castSucc = j := Fin.ext rfl
  have hb : m < t k.succ := by
    rcases lt_or_ge m (t k.succ) with h | h
    · exact h
    · exfalso
      rcases eq_or_lt_of_le h with h' | h'
      · exact hrange k.succ h'.symm
      · have := hjmax k.succ h'
        rw [Fin.le_def] at this
        simp [hk] at this
  obtain ⟨c, d, hcd⟩ := hpiece k
  rw [hkc] at hcd
  have hj0 : 0 ≤ t j := by rw [← ht0]; exact htm.monotone (Fin.zero_le _)
  have hcrit := REV.interior_max c d (t j) (t k.succ) m hjJ hb (fun s h1 h2 => by
    rw [← hcd s ⟨h1.le, h2.le⟩, ← hcd m ⟨hjJ.le, hb.le⟩]
    exact hglob s (by linarith))
  rcases lt_or_eq_of_le hcrit.2 with hdneg | hdzero
  · refine ⟨m, hm.1, hm.2, hglob, Or.inr ⟨k, ?_, hb, c, d, hdneg, ?_, ?_⟩⟩
    · rw [hkc]; exact hjJ
    · rw [hkc]; exact hcd
    · have hd2 : 2 * d ≠ 0 := by linarith
      rw [eq_div_iff hd2]; linarith [hcrit.1]
  · -- flat revenue on the piece: the left breakpoint is also a maximizer
    have hc : c = 0 := by have := hcrit.1; rw [hdzero] at this; linarith
    have hRj : R (t j) = R m := by
      rw [hcd (t j) ⟨le_rfl, (hjJ.trans hb).le⟩, hcd m ⟨hjJ.le, hb.le⟩, hc, hdzero]; ring
    refine ⟨t j, hj0, ?_, fun l hl => ?_, Or.inl ⟨j, rfl⟩⟩
    · exact htm.monotone (Fin.le_last j)
    · have := hglob l hl
      show R l ≤ R (t j)
      linarith
