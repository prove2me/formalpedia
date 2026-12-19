-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.cubic_logical_pi_eighth
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T12:40:03.63568+00:00
-- url     : https://prove2.me/submissions/e8bad19e-5b1d-4df7-8c81-1970f61cec77

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12

namespace CombAnalysis
open Filter Topology

def w (k : ℤ) : ℝ := (if k = 0 then 1 else 0) + 1 / (k : ℝ)^2

theorem sw : Summable w := by
  unfold w
  exact (summable_of_ne_finset_zero (s := {0}) (by simp)).add
    (Real.summable_one_div_int_pow.mpr (by decide))

def bound (a : ℝ) (f : SchwartzMap ℝ ℂ) :=
  SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ 2 0 f / a^2

variable {a : ℝ} {n : ℕ}

theorem est (ha : 0 < a) (j : Fin n) (f : SchwartzMap ℝ ℂ) (k : ℤ) :
    ‖f (combSupportPoint n a j k)‖ ≤ bound a f * w k := by
  have h₀ := (norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℂ f 0)
  by_cases hk : k = 0
  · simp only [hk,w,if_pos,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,div_zero,add_zero,mul_one,bound]
    exact (SchwartzMap.norm_le_seminorm ℂ f _).trans (le_add_of_nonneg_right (by positivity))
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hj := j.isLt
  have hn : 1 ≤ (n : ℤ) := by omega
  have hg : |k| ≤ |(j.val : ℤ) + n*k| := by
    rcases lt_or_gt_of_ne hk with h | h
    · have ht := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
        (show (0:ℤ) ≤ (n:ℤ)-1 by omega)
      rw [abs_of_neg h]
      exact le_trans (by linarith : -k ≤ -((j.val : ℤ) + n*k)) (neg_le_abs _)
    · rw [abs_of_pos h]
      have ht := mul_le_mul_of_nonneg_right hn h.le
      exact le_trans (by linarith : k ≤ (j.val : ℤ)+n*k) (le_abs_self _)
  have hb : a * |(k : ℝ)| ≤ ‖combSupportPoint n a j k‖ := by
    rw [Real.norm_eq_abs,combSupportPoint,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg) ha.le
  have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
      (norm_nonneg (f (combSupportPoint n a j k)))).trans
    (SchwartzMap.norm_pow_mul_le_seminorm ℂ f 2 _)
  rw [mul_pow,sq_abs] at hh
  simp only [bound,w,if_neg hk,zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₀) (by positivity))
  field_simp
  apply (le_div_iff₀ (sq_pos_of_ne_zero hk')).mpr
  linarith

theorem continuousComb (ha : 0 < a) (j : Fin n) :
    ∃ L : SchwartzMap ℝ ℂ →L[ℂ] ℂ, ∀ f, L f = ∑' k : ℤ, f (combSupportPoint n a j k) := by
  have sm (f : SchwartzMap ℝ ℂ) : Summable fun k : ℤ => f (combSupportPoint n a j k) :=
    (sw.mul_left (bound a f)).of_norm_bounded (est ha j f)
  let L : SchwartzMap ℝ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑' k : ℤ, f (combSupportPoint n a j k)
      map_add' := fun f g => (sm f).tsum_add (sm g)
      map_smul' := fun c f => by
        change ∑' k : ℤ, c * f (combSupportPoint n a j k) = c * ∑' k : ℤ, f (combSupportPoint n a j k)
        rw [tsum_mul_left] }
  have hb (i : ℕ) : Continuous (SchwartzMap.seminorm ℂ i 0 : SchwartzMap ℝ ℂ → ℝ) :=
    (schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (i,0)
  have hc : Continuous fun f => bound a f * ∑' k : ℤ, w k :=
    ((hb 0).add ((hb 2).div_const _)).mul continuous_const
  refine ⟨⟨L, ?_⟩, fun _ => rfl⟩
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun f => bound a f * ∑' k : ℤ, w k) (𝓝 0) (𝓝 0) := by
    simpa [bound] using hc.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _) ?_
  intro f
  exact (norm_tsum_le_tsum_norm (sm f).norm).trans
    (((sm f).norm.tsum_le_tsum (est ha j f) (sw.mul_left _)).trans_eq tsum_mul_left)

theorem clm (ha : 0 < a) (c : Fin n → ℂ) :
    ∃ T : SchwartzMap ℝ ℂ →L[ℂ] ℂ, ∀ f, T f = idealComb n a c f := by
  choose L hL using (continuousComb (n := n) ha)
  refine ⟨∑ j, c j • L j, fun f => ?_⟩
  simp [idealComb, hL]

theorem extract (ha : 0 < a) (i : Fin n) :
    ∃ f : SchwartzMap ℝ ℂ, ∀ c, idealComb n a c f = c i := by
  let b : ContDiffBump (a * i.val) := ⟨a/2,a,by positivity,by linarith⟩
  have hcomp : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  let f := hcomp.toSchwartzMap (by exact Complex.ofRealCLM.contDiff.comp b.contDiff)
  have h0 : f (combSupportPoint n a i 0) = 1 := by
    change (b (combSupportPoint n a i 0) : ℂ) = 1
    have hb := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [combSupportPoint,hb]
  have hzero (j : Fin n) (k : ℤ) (h : ¬ (j = i ∧ k = 0)) :
      f (combSupportPoint n a j k) = 0 := by
    change (b _ : ℂ) = 0
    have hh : (j.val : ℤ) + n*k - i.val ≠ 0 := by
      intro he
      apply h
      rcases lt_trichotomy k 0 with hk|hk|hk
      · have hlt := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg n)
        exfalso
        have hj := j.isLt
        linarith
      · subst k
        simp at he
        exact ⟨Fin.ext (by omega),rfl⟩
      · have hlt := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg n)
        exfalso
        have hi := i.isLt
        linarith
    have hb : (1 : ℤ) ≤ |(j.val : ℤ) + n*k - i.val| := Int.add_one_le_of_lt (abs_pos.mpr hh)
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    change a ≤ dist (combSupportPoint n a j k) (a * i.val)
    rw [Real.dist_eq,combSupportPoint, ← mul_sub, abs_mul, abs_of_pos ha]
    exact le_mul_of_one_le_right ha.le (by exact_mod_cast hb)
  refine ⟨f, fun c => ?_⟩
  rw [idealComb, Finset.sum_eq_single i]
  · rw [tsum_eq_single (0 : ℤ) (fun k hk => hzero i k (by simp [hk])),h0,mul_one]
  · intro j _ hj
    simp [hzero j _ (by simp [hj])]
  · simp

theorem inj (ha : 0 < a) : Function.Injective (idealComb n a) := by
  intro c d he
  funext i
  obtain ⟨f,hf⟩ := extract ha i
  rw [← hf c, ← hf d, he]

theorem residue (j : Fin 2) (k : ℤ) :
    (2 * ((j.val : ℤ) + 2 * k) ^ 3 + ((j.val : ℤ) + 2 * k) ^ 2 -
        2 * ((j.val : ℤ) + 2 * k)) % 8 = j.val := by
  have H : ∀ (i : Fin 2) (x : ZMod 8), 2 * (i.val + 2*x)^3 + (i.val + 2*x)^2 -
      2 * (i.val + 2*x) = i.val := by decide
  have hh := H j k
  let p := 2 * ((j.val : ℤ) + 2 * k) ^ 3 + ((j.val : ℤ) + 2 * k) ^ 2 -
        2 * ((j.val : ℤ) + 2 * k)
  have hp : (p : ZMod 8) = ((j.val : ℤ) : ZMod 8) := by unfold p; push_cast; exact hh
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mp hp
  unfold Int.ModEq at he
  exact he.trans (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega))

theorem on_grid (ha : 0 < a) (j : Fin 2) (k : ℤ) :
    cisPhase (cubicLogicalPhase a (combSupportPoint 2 a j k)) =
      cisPhase (Real.pi * j.val / 4) := by
  let p := 2 * ((j.val : ℤ) + 2 * k) ^ 3 + ((j.val : ℤ) + 2 * k) ^ 2 -
        2 * ((j.val : ℤ) + 2 * k)
  have he := Int.emod_add_mul_ediv p 8
  rw [show p % 8 = j.val from residue j k] at he
  have hh : (p : ℝ) = j.val + 8 * ((p/8 : ℤ) : ℝ) := by exact_mod_cast he.symm
  have eq : cubicLogicalPhase a (combSupportPoint 2 a j k) =
      Real.pi * j.val / 4 + (p/8 : ℤ) * (2 * Real.pi) := by
    calc
      _ = Real.pi / 4 * (p : ℝ) := by
        unfold cubicLogicalPhase combSupportPoint p
        push_cast
        rw [mul_div_cancel_left₀ _ ha.ne']
      _ = _ := by rw [hh]; ring
  rw [eq]
  unfold cisPhase
  push_cast
  rw [mul_add, Complex.exp_add]
  have hh' := Complex.exp_int_mul_two_pi_mul_I (p/8)
  rw [show Complex.I * (((p/8 : ℤ) : ℂ) * (2 * Real.pi)) =
    ((p/8 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring, hh',mul_one]
end CombAnalysis

theorem solution (alpha : ℝ) (ha : 0 < alpha) :
    (∀ j : Fin 2, ∀ k : ℤ,
      (2 * ((j.val : ℤ) + 2 * k) ^ 3 + ((j.val : ℤ) + 2 * k) ^ 2 -
        2 * ((j.val : ℤ) + 2 * k)) % 8 = j.val) ∧
    Function.Injective (idealComb 2 alpha) ∧
    (∀ c : Fin 2 → ℂ, ∃ T : SchwartzMap ℝ ℂ →L[ℂ] ℂ,
      ∀ f, T f = idealComb 2 alpha c f) ∧
    (∀ c : Fin 2 → ℂ, ∀ f : SchwartzMap ℝ ℂ,
      phasedComb 2 alpha c (cubicLogicalPhase alpha) f =
        idealComb 2 alpha (fun j => cisPhase (Real.pi * j.val / 4) * c j) f) ∧
    (∀ q : ℝ, cisPhase (cubicLogicalPhase alpha q) =
      cisPhase (Real.pi / (2 * alpha ^ 3) * q ^ 3) *
        cisPhase (Real.pi / 4 * ((q / alpha) ^ 2 - 2 * q / alpha))) ∧
    (∀ j : Fin 2, ∀ s : ℤ,
      cisPhase (cubicLogicalPhase alpha (combSupportPoint 2 alpha j s)) = cisPhase (Real.pi * j.val / 4)) := by
  refine ⟨CombAnalysis.residue, CombAnalysis.inj ha, CombAnalysis.clm ha, ?_, ?_,
    CombAnalysis.on_grid ha⟩
  · intro c f
    unfold phasedComb idealComb
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [CombAnalysis.on_grid ha, tsum_mul_left, mul_assoc, mul_left_comm]
  · intro q
    unfold cisPhase cubicLogicalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have h : (alpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
    ring

end
