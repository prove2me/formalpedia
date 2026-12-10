-- Prove2me | solution 1 for AccelSGDGrowth.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:31:52.086651+00:00
-- url     : https://prove2.me/submissions/ea9e022d-29d6-468d-9a2b-97243d536140

import Mathlib
import Definitions.hex_5c.hex_73.Def_AccelSGDGrowth_ClassF
import Definitions.hex_93.hex_fc.Def_AccelSGDGrowth_lowerL
import Theorems.hex_70.hex_ca.Thm_AccelSGDGrowth_eq_4_7

namespace AccelSGDGrowthLem41

open AccelSGDGrowth

theorem lemma_4_1_impl {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ)
    (x g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z = -(∑ i ∈ Finset.Icc 1 k, a i • g i))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (hh : ∀ u, h u = ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (u - x i) + phi m a x k u) :
    (IsMinOn h Set.univ (gradient (phiStar m a x k) z) ∧
      ∀ u : EuclideanSpace ℝ (Fin d), IsMinOn h Set.univ u → u = gradient (phiStar m a x k) z) ∧
    h (gradient (phiStar m a x k) z) =
      -phiStar m a x k z - ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i) ∧
    (∀ (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (xstar : EuclideanSpace ℝ (Fin d)),
      m ≤ L → ClassF m L f → IsMinOn f Set.univ xstar →
      lowerL f m a x g xstar (k + 1) ≤ f xstar) := by
  have hAk : 0 < cumWeight a k := by
    unfold cumWeight
    exact Finset.sum_pos ha ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  let ustar : EuclideanSpace ℝ (Fin d) :=
    (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)
  obtain ⟨hmax, huniq, hval, hgrad, _⟩ := (eq_4_7 hm a x k hk ha).1 z ustar rfl
  have hh_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      h u = -(inner ℝ z u - phi m a x k u) - ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i) := by
    intro u
    rw [hh u, hz, inner_neg_left, sum_inner]
    have h1 : ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (u - x i) =
        ∑ i ∈ Finset.Icc 1 k, inner ℝ (a i • g i) u -
          ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sub_right, real_inner_smul_left]; ring
    linarith
  have hmin : IsMinOn h Set.univ (gradient (phiStar m a x k) z) := by
    intro u _
    change h (gradient (phiStar m a x k) z) ≤ h u
    rw [hgrad, hh_eq ustar, hh_eq u]
    linarith [hmax u]
  have hmin_uniq : ∀ u, IsMinOn h Set.univ u → u = gradient (phiStar m a x k) z := by
    intro u hu
    have hle1 : h u ≤ h ustar := hu (Set.mem_univ ustar)
    have hle2 : h ustar ≤ h u := by rw [← hgrad]; exact hmin (Set.mem_univ u)
    have heq : inner ℝ z u - phi m a x k u = inner ℝ z ustar - phi m a x k ustar := by
      rw [hh_eq u, hh_eq ustar] at hle1 hle2; linarith
    rw [hgrad]
    exact huniq u heq
  have hmin_val : h (gradient (phiStar m a x k) z) =
      -phiStar m a x k z - ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i) := by
    rw [hgrad, hh_eq ustar, hval]
  refine ⟨⟨hmin, hmin_uniq⟩, hmin_val, fun L f xstar _ hf _ => ?_⟩
  have hsum_f : ∑ i ∈ Finset.Icc 1 k,
      a i * (f (x i) - inner ℝ (g i - gradient f (x i)) (xstar - x i)) + h xstar ≤
      cumWeight a k * f xstar := by
    rw [hh xstar]
    unfold phi cumWeight
    rw [Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hai : 0 < a i := ha i hi
    have hsc := hf.2.2 (x i) xstar
    have hlin : inner ℝ (g i - gradient f (x i)) (xstar - x i) =
        inner ℝ (g i) (xstar - x i) - inner ℝ (gradient f (x i)) (xstar - x i) :=
      inner_sub_left _ _ _
    have hmul := mul_le_mul_of_nonneg_left hsc hai.le
    nlinarith [hlin]
  have hle_star : h (gradient (phiStar m a x k) z) ≤ h xstar := hmin (Set.mem_univ xstar)
  have hcomb : ∑ i ∈ Finset.Icc 1 k,
      a i * (f (x i) - inner ℝ (g i - gradient f (x i)) (xstar - x i)) -
      phiStar m a x k z - ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i) ≤
      cumWeight a k * f xstar := by
    linarith [hmin_val, hle_star, hsum_f]
  unfold lowerL
  simp only [Nat.add_sub_cancel]
  rw [← hz]
  have hdiv := div_le_div_of_nonneg_right hcomb hAk.le
  have hlhs : (∑ i ∈ Finset.Icc 1 k,
        a i * (f (x i) - inner ℝ (g i - gradient f (x i)) (xstar - x i)) -
        phiStar m a x k z - ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i)) / cumWeight a k =
      1 / cumWeight a k * ∑ i ∈ Finset.Icc 1 k,
        a i * (f (x i) - inner ℝ (g i - gradient f (x i)) (xstar - x i)) -
      1 / cumWeight a k * phiStar m a x k z -
      1 / cumWeight a k * ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i) := by ring
  have hrhs : cumWeight a k * f xstar / cumWeight a k = f xstar :=
    mul_div_cancel_left₀ (f xstar) hAk.ne'
  linarith

end AccelSGDGrowthLem41

open AccelSGDGrowth

theorem solution {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ)
    (x g : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z = -(∑ i ∈ Finset.Icc 1 k, a i • g i))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (hh : ∀ u, h u = ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (u - x i) + phi m a x k u) :
    (IsMinOn h Set.univ (gradient (phiStar m a x k) z) ∧
      ∀ u : EuclideanSpace ℝ (Fin d), IsMinOn h Set.univ u → u = gradient (phiStar m a x k) z) ∧
    h (gradient (phiStar m a x k) z) =
      -phiStar m a x k z - ∑ i ∈ Finset.Icc 1 k, a i * inner ℝ (g i) (x i) ∧
    (∀ (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (xstar : EuclideanSpace ℝ (Fin d)),
      m ≤ L → ClassF m L f → IsMinOn f Set.univ xstar →
      lowerL f m a x g xstar (k + 1) ≤ f xstar) :=
  AccelSGDGrowthLem41.lemma_4_1_impl hm a x g k hk ha z hz h hh
