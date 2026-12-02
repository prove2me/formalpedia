-- Prove2me | solution 1 for GeoRobustLearn.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:58:29.930218+00:00
-- url     : https://prove2.me/submissions/e3abcf0d-49a5-4c2b-a85b-4781c3fb6404

import Definitions.hex_c0.hex_20.Def_GeoRobustLearn_OffsetLift
import Definitions.hex_fc.hex_d2.Def_GeoRobustLearn_CertDefect

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn.Dev.Calc

open GeoLipLearn.Agnostic GeoRobustLearn

theorem lift_add {d : ℕ} (x y : Space d) (a b : ℝ) : lift (x + y) (a + b) = lift x a + lift y b := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

theorem lift_smul {d : ℕ} (t : ℝ) (x : Space d) (a : ℝ) : lift (t • x) (t * a) = t • lift x a := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc]
  | cast i => simp [lift, Fin.snoc]

theorem lift_eq_sum {d : ℕ} (u : Space d) (a : ℝ) :
    lift u a = (∑ i : Fin d, u i • EuclideanSpace.single i.castSucc (1:ℝ)) +
      a • EuclideanSpace.single (Fin.last d) (1:ℝ) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [lift, Fin.snoc, EuclideanSpace.single_apply, Fin.castSucc_ne_last]
  | cast i =>
    simp only [lift, Fin.snoc, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [PiLp.single_apply, Fin.castSucc_ne_last]
    · intro b _ hb
      simp [PiLp.single_apply, Fin.castSucc_inj, hb]
    · simp

theorem fderiv_lift {d : ℕ} (L : Space (d+1) →L[ℝ] ℝ) (u : Space d) (a : ℝ) :
    L (lift u a) = (∑ i : Fin d, L (EuclideanSpace.single i.castSucc (1:ℝ)) * u i) +
      a * L (EuclideanSpace.single (Fin.last d) (1:ℝ)) := by
  rw [lift_eq_sum]
  simp [map_add, map_sum, mul_comm]

theorem diff_evalPoly {n : ℕ} (Q : Poly n) : Differentiable ℝ (evalPoly Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have e : evalPoly (MvPolynomial.C a : Poly n) = fun _ => a := by
      ext x; simp [evalPoly]
    rw [e]; exact differentiable_const a
  | add p q hp hq =>
    have e : evalPoly (p + q) = fun x => evalPoly p x + evalPoly q x := by
      ext x; simp [evalPoly]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have hx : Differentiable ℝ (fun x : Space n => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space n →L[ℝ] ℝ).differentiable
    have e : evalPoly (p * MvPolynomial.X i) = fun x => evalPoly p x * x i := by
      ext x; simp [evalPoly]
    rw [e]; exact hp.mul hx

theorem cs_bound {d : ℕ} (g : Fin d → ℝ) (u : Space d) :
    ∑ i, g i * u i ≤ Real.sqrt (∑ i, g i ^ 2) * ‖u‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ g (fun i => u i)
  rw [EuclideanSpace.norm_eq]
  simpa using h

theorem cs_bound' {d : ℕ} (g : Fin d → ℝ) (u : Space d) :
    -(Real.sqrt (∑ i, g i ^ 2) * ‖u‖) ≤ ∑ i, g i * u i := by
  have := cs_bound g (-u)
  simp [Finset.sum_neg_distrib, norm_neg] at this
  linarith

theorem mem_segment_param {d : ℕ} (x z : Space d) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    x + t • (z - x) ∈ segment ℝ x z := by
  refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
  simp [smul_sub, sub_smul]; abel

/-- derivative of a function along the lifted path -/
theorem path_mvt {d : ℕ} (F : Space (d+1) → ℝ) (hF : Differentiable ℝ F) (x z : Space d) (c : ℝ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      F (lift z 0) - F (lift x c) =
        fderiv ℝ F (lift (x + t • (z - x)) (c * (1 - t))) (lift (z - x) (-c)) := by
  set v : Space (d+1) := lift (z - x) (-c) with hv
  have hpt : ∀ t : ℝ, lift x c + t • v = lift (x + t • (z - x)) (c * (1 - t)) := by
    intro t
    have : c * (1 - t) = c + t * (-c) := by ring
    rw [this, lift_add, lift_smul]
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (lift x c + t • v))
      (fderiv ℝ F (lift x c + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => lift x c + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add (lift x c)
    exact (hF (lift x c + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F (lift x c + t • v))
    (fun t => fderiv ℝ F (lift x c + t • v) v) (zero_lt_one)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  refine ⟨t, ht, ?_⟩
  have e1 : lift x c + (1:ℝ) • v = lift z 0 := by
    rw [hpt]; simp
  simp only [sub_zero, div_one, zero_smul, add_zero, e1] at h
  rw [hpt] at h
  linarith

end GeoRobustLearn.Dev.Calc
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GeoRobustLearn

open GeoLipLearn.Agnostic

theorem chk_proposition_5_2 (d : ℕ) (hd : 1 ≤ d) (Q : GeoLipLearn.Agnostic.Poly (d+1))
    (x z : Space d) (r β : ℝ)
    (hr : ‖z - x‖ ≤ r) (hβ : 0 ≤ β)
    (hdef : ∀ y ∈ segment ℝ x z, ∀ a ∈ Set.Icc (-r) r,
      certDefect (evalPoly Q) (lift y a) ≤ β) :
    evalPoly Q (lift x (-r)) - β * r ≤ evalPoly Q (lift z 0) ∧
    evalPoly Q (lift z 0) ≤ evalPoly Q (lift x r) + β * r := by
  have hF := Dev.Calc.diff_evalPoly Q
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hr
  have hn := norm_nonneg (z - x)
  constructor
  · obtain ⟨t, ht, h⟩ := Dev.Calc.path_mvt (evalPoly Q) hF x z (-r)
    rw [Dev.Calc.fderiv_lift] at h
    have hd' := hdef _ (Dev.Calc.mem_segment_param x z t ht.1.le ht.2.le) (-r * (1 - t))
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    set p := lift (x + t • (z - x)) (-r * (1 - t))
    have hcs := Dev.Calc.cs_bound' (fun i : Fin d => fderiv ℝ (evalPoly Q) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) (z - x)
    have hG : Real.sqrt (∑ i : Fin d, (fderiv ℝ (evalPoly Q) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) ^ 2) = gradXNorm (evalPoly Q) p := rfl
    have hA : offsetDeriv (evalPoly Q) p = fderiv ℝ (evalPoly Q) p
      (EuclideanSpace.single (Fin.last d) (1:ℝ)) := rfl
    have hmax : gradXNorm (evalPoly Q) p - offsetDeriv (evalPoly Q) p ≤ β :=
      le_trans (le_max_right _ _) hd'
    have hG0 : 0 ≤ gradXNorm (evalPoly Q) p := Real.sqrt_nonneg _
    rw [hG] at hcs
    rw [← hA] at h
    have h1 : gradXNorm (evalPoly Q) p * ‖z - x‖ ≤ gradXNorm (evalPoly Q) p * r :=
      mul_le_mul_of_nonneg_left hr hG0
    have h2 : r * (gradXNorm (evalPoly Q) p - offsetDeriv (evalPoly Q) p) ≤ r * β :=
      mul_le_mul_of_nonneg_left hmax hr0
    simp only [neg_neg] at h
    nlinarith
  · obtain ⟨t, ht, h⟩ := Dev.Calc.path_mvt (evalPoly Q) hF x z r
    rw [Dev.Calc.fderiv_lift] at h
    have hd' := hdef _ (Dev.Calc.mem_segment_param x z t ht.1.le ht.2.le) (r * (1 - t))
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    set p := lift (x + t • (z - x)) (r * (1 - t))
    have hcs := Dev.Calc.cs_bound (fun i : Fin d => fderiv ℝ (evalPoly Q) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) (z - x)
    have hG : Real.sqrt (∑ i : Fin d, (fderiv ℝ (evalPoly Q) p
      (EuclideanSpace.single i.castSucc (1:ℝ))) ^ 2) = gradXNorm (evalPoly Q) p := rfl
    have hA : offsetDeriv (evalPoly Q) p = fderiv ℝ (evalPoly Q) p
      (EuclideanSpace.single (Fin.last d) (1:ℝ)) := rfl
    have hmax : gradXNorm (evalPoly Q) p - offsetDeriv (evalPoly Q) p ≤ β :=
      le_trans (le_max_right _ _) hd'
    have hG0 : 0 ≤ gradXNorm (evalPoly Q) p := Real.sqrt_nonneg _
    rw [hG] at hcs
    rw [← hA] at h
    have h1 : gradXNorm (evalPoly Q) p * ‖z - x‖ ≤ gradXNorm (evalPoly Q) p * r :=
      mul_le_mul_of_nonneg_left hr hG0
    have h2 : r * (gradXNorm (evalPoly Q) p - offsetDeriv (evalPoly Q) p) ≤ r * β :=
      mul_le_mul_of_nonneg_left hmax hr0
    have e : -(-r) = r := by ring
    nlinarith

end GeoRobustLearn
end

theorem solution : type_of% @GeoRobustLearn.chk_proposition_5_2 := @GeoRobustLearn.chk_proposition_5_2
