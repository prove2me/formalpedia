-- Prove2me | solution 1 for EthierKurtz.ex_smooth_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:37:34.403587+00:00
-- url     : https://prove2.me/submissions/d594e195-ea7c-4e08-b4db-f295aefd3fe4

import Theorems.hex_ff.hex_40.Thm_OAI_EuclideanRamsey_compact_taylor_bound
import Theorems.hex_5c.hex_46.Thm_FunctionalInequalities_Analysis_locallyLipschitz_matrixEntries_sqrt_readable
import Theorems.hex_6b.hex_4e.Thm_EthierKurtz_ex_compactness
import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion
import Mathlib
-- ===== EXNoise =====

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

/-- Rademacher sign vector. -/
noncomputable def sgnv (v : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => if v j then (1 : ℝ) else -1)

lemma sgnv_apply (v : Fin d → Bool) (j : Fin d) : sgnv v j = if v j then (1 : ℝ) else -1 := rfl

lemma sgnv_sq (v : Fin d → Bool) (j : Fin d) : sgnv v j * sgnv v j = 1 := by
  rw [sgnv_apply]; split_ifs <;> norm_num

lemma norm_sgnv_sq (v : Fin d → Bool) : ‖sgnv v‖ ^ 2 = d := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [sq, sgnv_sq]

/-- uniform average over sign patterns -/
noncomputable def avgV (g : (Fin d → Bool) → ℝ) : ℝ :=
  (Fintype.card (Fin d → Bool) : ℝ)⁻¹ * ∑ v, g v

lemma avgV_add (g g' : (Fin d → Bool) → ℝ) : avgV (fun v => g v + g' v) = avgV g + avgV g' := by
  simp [avgV, Finset.sum_add_distrib, mul_add]

lemma avgV_sub (g g' : (Fin d → Bool) → ℝ) : avgV (fun v => g v - g' v) = avgV g - avgV g' := by
  simp [avgV, Finset.sum_sub_distrib, mul_sub]

lemma avgV_smul (c : ℝ) (g : (Fin d → Bool) → ℝ) : avgV (fun v => c * g v) = c * avgV g := by
  simp only [avgV, ← Finset.mul_sum]; ring

lemma avgV_const (c : ℝ) : avgV (fun _ : Fin d → Bool => c) = c := by
  simp only [avgV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := by positivity
  field_simp

lemma avgV_sum {ι : Type*} (s : Finset ι) (g : ι → (Fin d → Bool) → ℝ) :
    avgV (fun v => ∑ i ∈ s, g i v) = ∑ i ∈ s, avgV (g i) := by
  simp only [avgV, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma avgV_equiv (e : (Fin d → Bool) ≃ (Fin d → Bool)) (g : (Fin d → Bool) → ℝ) :
    avgV (fun v => g (e v)) = avgV g := by
  simp only [avgV]
  congr 1
  exact Equiv.sum_comp e g

lemma avgV_abs_le (g : (Fin d → Bool) → ℝ) (C : ℝ) (hg : ∀ v, |g v| ≤ C) : |avgV g| ≤ C := by
  have hc : (0 : ℝ) < Fintype.card (Fin d → Bool) := by positivity
  simp only [avgV]
  rw [abs_mul, abs_inv, abs_of_pos hc]
  rw [inv_mul_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => hg v).trans ?_
  simp [mul_comm]

lemma avgV_mono (g g' : (Fin d → Bool) → ℝ) (h : ∀ v, g v ≤ g' v) : avgV g ≤ avgV g' := by
  simp only [avgV]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => h v) (by positivity)

/-- an involution that negates `g` forces average zero -/
lemma avgV_eq_zero_of_inv (e : (Fin d → Bool) ≃ (Fin d → Bool)) (g : (Fin d → Bool) → ℝ)
    (hg : ∀ v, g (e v) = - g v) : avgV g = 0 := by
  have h1 := avgV_equiv e g
  simp_rw [hg] at h1
  have h2 : avgV (fun v => - g v) = - avgV g := by
    have := avgV_smul (-1) g; simpa using this
  rw [h2] at h1; linarith

/-- global sign flip -/
def flipAll : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun v j := !v j
  invFun v j := !v j
  left_inv v := by ext j; simp
  right_inv v := by ext j; simp

lemma sgnv_flipAll (v : Fin d → Bool) : sgnv (flipAll v) = - sgnv v := by
  ext j; simp only [sgnv_apply, flipAll, Equiv.coe_fn_mk, PiLp.neg_apply]
  cases v j <;> simp

/-- flip a single coordinate -/
def flipOne (k : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun v := Function.update v k (!v k)
  invFun v := Function.update v k (!v k)
  left_inv v := by ext j; by_cases h : j = k <;> simp [Function.update, h]
  right_inv v := by ext j; by_cases h : j = k <;> simp [Function.update, h]

lemma sgnv_flipOne_self (k : Fin d) (v : Fin d → Bool) : sgnv (flipOne k v) k = - sgnv v k := by
  simp only [sgnv_apply, flipOne, Equiv.coe_fn_mk, Function.update_self]
  cases v k <;> simp

lemma sgnv_flipOne_ne (k l : Fin d) (h : l ≠ k) (v : Fin d → Bool) :
    sgnv (flipOne k v) l = sgnv v l := by
  simp only [sgnv_apply, flipOne, Equiv.coe_fn_mk, Function.update_of_ne h]

lemma avgV_odd (g : (Fin d → Bool) → ℝ) (hg : ∀ v, g (flipAll v) = - g v) : avgV g = 0 :=
  avgV_eq_zero_of_inv flipAll g hg

lemma avgV_coord_mul (k l : Fin d) :
    avgV (fun v => sgnv v k * sgnv v l) = if k = l then 1 else 0 := by
  split_ifs with h
  · subst h; simp_rw [sgnv_sq]; exact avgV_const 1
  · refine avgV_eq_zero_of_inv (flipOne k) _ fun v => ?_
    rw [sgnv_flipOne_self, sgnv_flipOne_ne k l (Ne.symm h)]; ring

lemma sgnv_eq_sum (v : Fin d → Bool) :
    sgnv v = ∑ k, sgnv v k • EuclideanSpace.single k (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- second moments of `σ s` for a bilinear form -/
lemma avgV_bilin (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (σ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    avgV (fun v => B (σ (sgnv v)) (σ (sgnv v))) =
      ∑ k, B (σ (EuclideanSpace.single k 1)) (σ (EuclideanSpace.single k 1)) := by
  have e : ∀ v, B (σ (sgnv v)) (σ (sgnv v)) = ∑ k, ∑ l, (sgnv v k * sgnv v l) *
      B (σ (EuclideanSpace.single k 1)) (σ (EuclideanSpace.single l 1)) := by
    intro v
    conv_lhs => rw [sgnv_eq_sum v]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [e]
  rw [avgV_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [avgV_sum]
  rw [Finset.sum_eq_single k]
  · rw [show (fun v => sgnv v k * sgnv v k * B (σ (EuclideanSpace.single k 1))
        (σ (EuclideanSpace.single k 1))) = fun v => B (σ (EuclideanSpace.single k 1))
        (σ (EuclideanSpace.single k 1)) * (sgnv v k * sgnv v k) from funext fun v => by ring,
      avgV_smul, avgV_coord_mul]; simp
  · intro l _ hl
    rw [show (fun v => sgnv v k * sgnv v l * B (σ (EuclideanSpace.single k 1))
        (σ (EuclideanSpace.single l 1))) = fun v => B (σ (EuclideanSpace.single k 1))
        (σ (EuclideanSpace.single l 1)) * (sgnv v k * sgnv v l) from funext fun v => by ring,
      avgV_smul, avgV_coord_mul, if_neg (Ne.symm hl)]; simp
  · simp

lemma coord_eq_inner (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x i = ⟪EuclideanSpace.single i (1 : ℝ), x⟫ := by
  rw [EuclideanSpace.inner_single_left]; simp

lemma vec_eq_sum (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

lemma bilin_expand (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    B x y = ∑ i, ∑ j, x i * y j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  conv_lhs => rw [vec_eq_sum x, vec_eq_sum y]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- the trace identity `∑ₖ B(σeₖ,σeₖ) = ∑ᵢⱼ (A eⱼ)ᵢ B(eᵢ,eⱼ)` when `σσ = A`, `σ` symmetric -/
lemma trace_identity (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (σ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hσσ : ∀ u, σ (σ u) = A u) (hσs : ∀ u w, ⟪σ u, w⟫ = ⟪u, σ w⟫) :
    ∑ k, B (σ (EuclideanSpace.single k 1)) (σ (EuclideanSpace.single k 1)) =
      ∑ i, ∑ j, (A (EuclideanSpace.single j 1)) i *
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp_rw [bilin_expand B (σ _) (σ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have h1 : ∀ k, (σ (EuclideanSpace.single k 1)) i = (σ (EuclideanSpace.single i (1:ℝ))) k := by
    intro k
    rw [coord_eq_inner, ← hσs, real_inner_comm, ← coord_eq_inner]
  have h2 : ∀ k, (σ (EuclideanSpace.single k 1)) j = (σ (EuclideanSpace.single j (1:ℝ))) k := by
    intro k
    rw [coord_eq_inner, ← hσs, real_inner_comm, ← coord_eq_inner]
  simp_rw [h1, h2]
  rw [coord_eq_inner, ← hσσ, ← hσs]
  rw [PiLp.inner_apply]
  simp [mul_comm]

lemma fderiv_fderiv_apply_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (z u w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ f y w) z u = fderiv ℝ (fderiv ℝ f) z u w := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd z) (differentiableAt_const w)]
  simp

lemma diffusionOperator_const_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (β z : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator (fun _ => A) (fun _ => β) f z =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (A (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ f z β := by
  simp only [diffusionOperator, fderiv_fderiv_apply_eq hf]

lemma norm_noise_le {M : ℝ} (σ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hσσ : ∀ u, σ (σ u) = A u) (hσs : ∀ u w, ⟪σ u, w⟫ = ⟪u, σ w⟫) (hA : ‖A‖ ≤ M)
    (v : Fin d → Bool) : ‖σ (sgnv v)‖ ≤ Real.sqrt (M * d) := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq, hσs, hσσ]
  refine (real_inner_le_norm _ _).trans ?_
  calc ‖sgnv v‖ * ‖A (sgnv v)‖ ≤ ‖sgnv v‖ * (‖A‖ * ‖sgnv v‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖sgnv v‖ ^ 2 := by ring
    _ ≤ M * d := by rw [norm_sgnv_sq]; exact mul_le_mul_of_nonneg_right hA (by positivity)

set_option maxHeartbeats 2000000 in
/-- one step of the Rademacher chain reproduces the generator up to `O(h^{3/2})` -/
lemma one_step {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (z β : EuclideanSpace ℝ (Fin d))
      (σ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ u, σ (σ u) = A u) → (∀ u w, ⟪σ u, w⟫ = ⟪u, σ w⟫) → ‖A‖ ≤ M → ‖β‖ ≤ M →
      |avgV (fun v => f (z + h • β + Real.sqrt h • σ (sgnv v))) - f z -
          h * diffusionOperator (fun _ => A) (fun _ => β) f z| ≤ C * (h * Real.sqrt h) := by
  obtain ⟨K, hK0, hK⟩ := OAI.EuclideanRamsey.compact_taylor_bound hf hfc
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv (by norm_num)
  have hent : ∀ i j : Fin d, ∃ C, ∀ x, |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ C := by
    intro i j
    have hc : Continuous fun x => fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by fun_prop
    have hs : HasCompactSupport fun x => fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
      apply hfc.mono'
      intro x hx
      by_contra hxs
      apply hx
      have h1 : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h =>
        hxs (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport h1]
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun x => by simpa using hC x⟩
  choose Cij hCij using hent
  set C2 : ℝ := ∑ i, ∑ j, |Cij i j| with hC2def
  have hC20 : 0 ≤ C2 := by positivity
  have hC2 : ∀ x i j, |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ C2 := by
    intro x i j
    refine (hCij i j x).trans ((le_abs_self _).trans ?_)
    rw [hC2def]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |Cij i j|) (fun _ _ => by positivity)
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => |Cij i j|) (fun _ _ => by positivity) (Finset.mem_univ j)
  set c1 : ℝ := M + Real.sqrt (M * d) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  refine ⟨(1 / 2) * ((d : ℝ) ^ 2 * C2) * M ^ 2 + K * c1 ^ 3, by positivity, ?_⟩
  intro h hh0 hh1 z β σ A hσσ hσs hA hβ
  set sh := Real.sqrt h with hsh
  have hsh0 : 0 < sh := Real.sqrt_pos.mpr hh0
  have hshsq : sh * sh = h := Real.mul_self_sqrt hh0.le
  have hhsh : h ≤ sh := by
    rw [← hshsq]; have : sh ≤ 1 := Real.sqrt_le_one.mpr hh1
    nlinarith
  -- norm of the noise
  have hnoise : ∀ v, ‖σ (sgnv v)‖ ≤ Real.sqrt (M * d) := by
    intro v
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, hσs, hσσ]
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖sgnv v‖ * ‖A (sgnv v)‖ ≤ ‖sgnv v‖ * (‖A‖ * ‖sgnv v‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ * ‖sgnv v‖ ^ 2 := by ring
      _ ≤ M * d := by rw [norm_sgnv_sq]; exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hΔ : ∀ v, ‖h • β + sh • σ (sgnv v)‖ ≤ sh * c1 := by
    intro v
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hh0.le, Real.norm_of_nonneg hsh0.le, hc1, mul_add]
    exact add_le_add (mul_le_mul hhsh hβ (norm_nonneg _) hsh0.le)
      (mul_le_mul_of_nonneg_left (hnoise v) hsh0.le)
  set D1 := fderiv ℝ f z
  set D2 := fderiv ℝ (fderiv ℝ f) z
  set R : (Fin d → Bool) → ℝ := fun v => f (z + (h • β + sh • σ (sgnv v))) - f z -
    D1 (h • β + sh • σ (sgnv v)) -
    (1 / 2 : ℝ) * D2 (h • β + sh • σ (sgnv v)) (h • β + sh • σ (sgnv v)) with hR
  have hRb : ∀ v, |R v| ≤ K * c1 ^ 3 * (h * sh) := by
    intro v
    have := hK z (h • β + sh • σ (sgnv v))
    rw [iteratedFDeriv_two_apply] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    refine this.trans ?_
    calc K * ‖h • β + sh • σ (sgnv v)‖ ^ 3 ≤ K * (sh * c1) ^ 3 := by gcongr; exact hΔ v
      _ = K * c1 ^ 3 * (sh * sh * sh) := by ring
      _ = K * c1 ^ 3 * (h * sh) := by rw [hshsq]
  have hexp : ∀ v, f (z + h • β + sh • σ (sgnv v)) = f z + h * D1 β + sh * D1 (σ (sgnv v)) +
      (1 / 2 : ℝ) * (h ^ 2 * D2 β β + h * sh * (D2 β (σ (sgnv v)) + D2 (σ (sgnv v)) β) +
        h * D2 (σ (sgnv v)) (σ (sgnv v))) + R v := by
    intro v
    simp only [hR, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, add_assoc]
    have : sh * (sh * D2 (σ (sgnv v)) (σ (sgnv v))) = h * D2 (σ (sgnv v)) (σ (sgnv v)) := by
      rw [← mul_assoc, hshsq]
    rw [← this]; ring
  simp_rw [hexp]
  have hodd1 : avgV (fun v => D1 (σ (sgnv v))) = 0 :=
    avgV_odd _ fun v => by rw [sgnv_flipAll, map_neg, map_neg]
  have hodd2 : avgV (fun v => D2 β (σ (sgnv v)) + D2 (σ (sgnv v)) β) = 0 :=
    avgV_odd _ fun v => by
      simp only [sgnv_flipAll, map_neg, ContinuousLinearMap.neg_apply]; ring
  have hsec : avgV (fun v => D2 (σ (sgnv v)) (σ (sgnv v))) =
      ∑ i, ∑ j, (A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [avgV_bilin, trace_identity D2 σ A hσσ hσs]
  have havg : avgV (fun v => f z + h * D1 β + sh * D1 (σ (sgnv v)) +
      (1 / 2 : ℝ) * (h ^ 2 * D2 β β + h * sh * (D2 β (σ (sgnv v)) + D2 (σ (sgnv v)) β) +
        h * D2 (σ (sgnv v)) (σ (sgnv v))) + R v) =
      f z + h * D1 β + (1 / 2 : ℝ) * (h ^ 2 * D2 β β + h * avgV
        (fun v => D2 (σ (sgnv v)) (σ (sgnv v)))) + avgV R := by
    rw [avgV_add, avgV_add, avgV_add, avgV_const, avgV_smul, hodd1, avgV_smul, avgV_add,
      avgV_add, avgV_const, avgV_smul, hodd2, avgV_smul]
    ring
  rw [havg, hsec, diffusionOperator_const_eq hf2]
  have hR' := avgV_abs_le R _ hRb
  have hD2b : |D2 β β| ≤ ((d : ℝ) ^ 2 * C2) * M ^ 2 := by
    rw [bilin_expand D2 β β]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hβi : ∀ i, |β i| ≤ M := fun i => by
      have := PiLp.norm_apply_le β i
      rw [Real.norm_eq_abs] at this; exact this.trans hβ
    calc ∑ i, |∑ j, β i * β j * D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
        ≤ ∑ i : Fin d, ∑ j : Fin d, M * M * C2 := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hβi i) (hβi j) (abs_nonneg _) hM) (hC2 z i j)
            (abs_nonneg _) (by positivity)
      _ = ((d : ℝ) ^ 2 * C2) * M ^ 2 := by simp; ring
  have hh2 : h ^ 2 ≤ h * sh := by rw [sq]; exact mul_le_mul_of_nonneg_left hhsh hh0.le
  have e : f z + h * D1 β + (1 / 2 : ℝ) * (h ^ 2 * D2 β β + h * ∑ i, ∑ j,
      (A (EuclideanSpace.single j 1)) i * D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      + avgV R - f z - h * ((1 / 2 : ℝ) * (∑ i, ∑ j, (A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) + D1 β) =
      (1 / 2 : ℝ) * h ^ 2 * D2 β β + avgV R := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / 2 * h ^ 2)]
  have : 1 / 2 * h ^ 2 * |D2 β β| ≤ 1 / 2 * ((d : ℝ) ^ 2 * C2) * M ^ 2 * (h * sh) := by
    calc 1 / 2 * h ^ 2 * |D2 β β| ≤ 1 / 2 * (h * sh) * (((d : ℝ) ^ 2 * C2) * M ^ 2) := by
          gcongr
      _ = _ := by ring
  nlinarith [hR']

/-- uniform bounds on first and second partial derivatives of a test function -/
lemma deriv_entry_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (i j : Fin d), |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ C ∧
      |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C := by
  have hD1c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv (by norm_num)
  have h1 : ∀ i : Fin d, ∃ C, ∀ x, |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ C := by
    intro i
    have hc : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) := by fun_prop
    have hs : HasCompactSupport fun x => fderiv ℝ f x (EuclideanSpace.single i 1) := by
      apply hfc.mono'
      intro x hx
      by_contra hxs
      apply hx
      have h1 : x ∉ tsupport (fderiv ℝ f) := fun h => hxs (tsupport_fderiv_subset ℝ h)
      simp [image_eq_zero_of_notMem_tsupport h1]
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun x => by simpa using hC x⟩
  have h2 : ∀ i j : Fin d, ∃ C, ∀ x, |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ C := by
    intro i j
    have hc : Continuous fun x => fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by fun_prop
    have hs : HasCompactSupport fun x => fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
      apply hfc.mono'
      intro x hx
      by_contra hxs
      apply hx
      have h1 : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h =>
        hxs (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport h1]
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun x => by simpa using hC x⟩
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  refine ⟨∑ i, |C1 i| + ∑ i, ∑ j, |C2 i j|, by positivity, fun x i j => ⟨?_, ?_⟩⟩
  · refine (hC1 i x).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun i => |C1 i|) (fun _ _ => by positivity) (Finset.mem_univ i)
    have h0 : (0 : ℝ) ≤ ∑ i, ∑ j, |C2 i j| := by positivity
    linarith
  · refine (hC2 i j x).trans ((le_abs_self _).trans ?_)
    have h3 := Finset.single_le_sum (f := fun j => |C2 i j|) (fun _ _ => by positivity)
      (Finset.mem_univ j)
    have h4 := Finset.single_le_sum (f := fun i => ∑ j, |C2 i j|) (fun _ _ => by positivity)
      (Finset.mem_univ i)
    have h0 : (0 : ℝ) ≤ ∑ i, |C1 i| := by positivity
    linarith

end EthierKurtz.EX

-- ===== EXChain =====

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

/-- grid time `k h` -/
noncomputable def gridT (h : ℝ) (k : ℕ) : ℝ≥0 := ((k : ℝ) * h).toNNReal

/-- the Rademacher chain: `Z_{k+1} = Z_k + h b(kh, Z_k) + √h σ(kh, Z_k) ε_k` for `k < N`, frozen after. -/
noncomputable def chainZ (h : ℝ) (N : ℕ)
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) → EuclideanSpace ℝ (Fin d)
  | 0, w => w.1
  | k + 1, w =>
    if hk : k < N then
      chainZ h N bb σ k w + h • bb (gridT h k, chainZ h N bb σ k w) +
        Real.sqrt h • σ (gridT h k, chainZ h N bb σ k w) (sgnv (w.2 ⟨k, hk⟩))
    else chainZ h N bb σ k w

/-! ### the probability space -/

/-- uniform law of the noise -/
noncomputable def unifS (d N : ℕ) : Measure (Fin N → Fin d → Bool) :=
  (Fintype.card (Fin N → Fin d → Bool) : ℝ≥0∞)⁻¹ • Measure.count

instance (d N : ℕ) : IsProbabilityMeasure (unifS d N) := by
  constructor
  simp only [unifS, Measure.smul_apply, smul_eq_mul, Measure.count_univ]
  rw [ENat.card_eq_coe_fintype_card]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

section unif
variable {N : ℕ}

lemma unifS_real_singleton (ε : Fin N → Fin d → Bool) :
    (unifS d N).real {ε} = (Fintype.card (Fin N → Fin d → Bool) : ℝ)⁻¹ := by
  simp [unifS, Measure.real, Measure.count_singleton]

lemma integral_unifS (g : (Fin N → Fin d → Bool) → ℝ) :
    ∫ ε, g ε ∂(unifS d N) = (Fintype.card (Fin N → Fin d → Bool) : ℝ)⁻¹ * ∑ ε, g ε := by
  rw [integral_fintype Integrable.of_finite]
  simp [unifS_real_singleton, Finset.mul_sum]

lemma update_funSplitAt_symm (j : Fin N) (v v' : Fin d → Bool)
    (r : {i // i ≠ j} → Fin d → Bool) :
    Function.update ((Equiv.funSplitAt j (Fin d → Bool)).symm (v', r)) j v =
      (Equiv.funSplitAt j (Fin d → Bool)).symm (v, r) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, hi, Function.update_of_ne hi]

lemma sum_avg_update (j : Fin N) (g : (Fin N → Fin d → Bool) → ℝ) :
    ∑ ε, avgV (fun v => g (Function.update ε j v)) = ∑ ε, g ε := by
  have hc : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := by positivity
  simp only [avgV, ← Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.funSplitAt j (Fin d → Bool)).symm,
    ← Equiv.sum_comp (Equiv.funSplitAt j (Fin d → Bool)).symm (g := g), Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp_rw [update_funSplitAt_symm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul,
    Finset.sum_comm]

/-- one-coordinate averaging under the product law -/
lemma integral_avg_update (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) → ℝ) (hF : Measurable F)
    (C : ℝ) (hFb : ∀ w, |F w| ≤ C) (j : Fin N) :
    ∫ w, F w ∂(μ.prod (unifS d N)) =
      ∫ w, avgV (fun v => F (w.1, Function.update w.2 j v)) ∂(μ.prod (unifS d N)) := by
  have hFi : Integrable F (μ.prod (unifS d N)) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact hFb w)
  have hGm : Measurable fun w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) =>
      avgV (fun v => F (w.1, Function.update w.2 j v)) := by
    refine measurable_from_prod_countable_left fun ε => ?_
    simp only [avgV]
    refine Measurable.const_mul (Finset.measurable_sum _ fun v _ => ?_) _
    exact hF.comp (measurable_id.prodMk measurable_const)
  have hGi : Integrable (fun w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) =>
      avgV (fun v => F (w.1, Function.update w.2 j v))) (μ.prod (unifS d N)) :=
    Integrable.of_bound hGm.aestronglyMeasurable C (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact avgV_abs_le _ _ fun v => hFb _)
  rw [integral_prod _ hFi, integral_prod _ hGi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_unifS, integral_unifS, sum_avg_update j (fun ε => F (x, ε))]

end unif

section chain

variable (h : ℝ) (N : ℕ)
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

lemma chainZ_zero (w) : chainZ h N bb σ 0 w = w.1 := rfl

lemma chainZ_succ_of_lt (k : ℕ) (hk : k < N) (w) : chainZ h N bb σ (k + 1) w =
    chainZ h N bb σ k w + h • bb (gridT h k, chainZ h N bb σ k w) +
      Real.sqrt h • σ (gridT h k, chainZ h N bb σ k w) (sgnv (w.2 ⟨k, hk⟩)) := by
  simp [chainZ, hk]

lemma chainZ_succ_of_le (k : ℕ) (hk : N ≤ k) (w) : chainZ h N bb σ (k + 1) w =
    chainZ h N bb σ k w := by
  simp [chainZ, not_lt.mpr hk]

/-- `Z_k` does not depend on the noise at indices `j ≥ k`. -/
lemma chainZ_update (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ε : Fin N → Fin d → Bool)
    (j : Fin N) (hj : k ≤ j.val) (v : Fin d → Bool) :
    chainZ h N bb σ k (x, Function.update ε j v) = chainZ h N bb σ k (x, ε) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (by omega)
    by_cases hk : k < N
    · rw [chainZ_succ_of_lt _ _ _ _ k hk, chainZ_succ_of_lt _ _ _ _ k hk, ih']
      have : (Function.update ε j v) ⟨k, hk⟩ = ε ⟨k, hk⟩ := by
        rw [Function.update_of_ne]; intro he; rw [← he] at hj; simp at hj
      simp only [this]
    · rw [chainZ_succ_of_le _ _ _ _ k (not_lt.mp hk), chainZ_succ_of_le _ _ _ _ k (not_lt.mp hk), ih']

lemma chainZ_succ_update (k : ℕ) (hk : k < N) (x : EuclideanSpace ℝ (Fin d))
    (ε : Fin N → Fin d → Bool) (v : Fin d → Bool) :
    chainZ h N bb σ (k + 1) (x, Function.update ε ⟨k, hk⟩ v) =
      chainZ h N bb σ k (x, ε) + h • bb (gridT h k, chainZ h N bb σ k (x, ε)) +
        Real.sqrt h • σ (gridT h k, chainZ h N bb σ k (x, ε)) (sgnv v) := by
  rw [chainZ_succ_of_lt _ _ _ _ k hk, chainZ_update _ _ _ _ k x ε ⟨k, hk⟩ le_rfl]
  simp

lemma measurable_chainZ (hbb : ∀ t, Measurable fun x => bb (t, x))
    (hσ : ∀ t, Measurable fun x => σ (t, x)) (k : ℕ) :
    Measurable (chainZ h N bb σ k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    by_cases hk : k < N
    · have e : chainZ h N bb σ (k + 1) = fun w => chainZ h N bb σ k w +
          h • bb (gridT h k, chainZ h N bb σ k w) +
          Real.sqrt h • σ (gridT h k, chainZ h N bb σ k w) (sgnv (w.2 ⟨k, hk⟩)) :=
        funext fun w => chainZ_succ_of_lt _ _ _ _ k hk w
      rw [e]
      have h1 : Measurable fun w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) =>
          sgnv (w.2 ⟨k, hk⟩) :=
        (measurable_of_countable (fun ε : Fin N → Fin d → Bool => sgnv (ε ⟨k, hk⟩))).comp
          measurable_snd
      have h2 : Measurable fun w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) =>
          bb (gridT h k, chainZ h N bb σ k w) :=
        Measurable.comp (g := fun x => bb (gridT h k, x)) (f := chainZ h N bb σ k) (hbb _) ih
      have h3 : Measurable fun w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) =>
          σ (gridT h k, chainZ h N bb σ k w) :=
        Measurable.comp (g := fun x => σ (gridT h k, x)) (f := chainZ h N bb σ k) (hσ _) ih
      have h4 : Measurable fun w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) =>
          σ (gridT h k, chainZ h N bb σ k w) (sgnv (w.2 ⟨k, hk⟩)) := by
        refine measurable_from_prod_countable_left fun ε => ?_
        have h5 : Measurable fun x : EuclideanSpace ℝ (Fin d) => σ (gridT h k, chainZ h N bb σ k (x, ε)) :=
          h3.comp (measurable_id.prodMk measurable_const)
        exact h5.apply_continuousLinearMap (sgnv (ε ⟨k, hk⟩))
      exact Measurable.add (Measurable.add ih (h2.const_smul h)) (h4.const_smul (Real.sqrt h))
    · have e : chainZ h N bb σ (k + 1) = chainZ h N bb σ k :=
        funext fun w => chainZ_succ_of_le _ _ _ _ k (not_lt.mp hk) w
      rw [e]; exact ih

end chain

/-! ### interpolation -/

/-- the interpolation weight of step `k` at time `t` -/
noncomputable def rho (h : ℝ) (k : ℕ) (t : ℝ≥0) : ℝ := min (max ((t : ℝ) / h - k) 0) 1

lemma rho_nonneg (h : ℝ) (k : ℕ) (t : ℝ≥0) : 0 ≤ rho h k t :=
  le_min (le_max_right _ _) zero_le_one

lemma rho_le_one (h : ℝ) (k : ℕ) (t : ℝ≥0) : rho h k t ≤ 1 := min_le_right _ _

lemma rho_eq_one {h : ℝ} (hh : 0 < h) {k : ℕ} {t : ℝ≥0} (ht : ((k : ℝ) + 1) * h ≤ t) :
    rho h k t = 1 := by
  have : (k : ℝ) + 1 ≤ t / h := by rw [le_div_iff₀ hh]; exact ht
  simp only [rho]
  rw [min_eq_right]
  exact le_max_of_le_left (by linarith)

lemma rho_eq_zero {h : ℝ} (hh : 0 < h) {k : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ k * h) :
    rho h k t = 0 := by
  have : (t : ℝ) / h ≤ k := by rw [div_le_iff₀ hh]; exact ht
  simp only [rho]
  rw [max_eq_right (by linarith)]; simp

lemma continuous_rho (h : ℝ) (k : ℕ) : Continuous (rho h k) := by
  unfold rho; fun_prop

/-- the piecewise linear interpolation of the chain -/
noncomputable def chainX (h : ℝ) (N : ℕ)
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool)) : EuclideanSpace ℝ (Fin d) :=
  chainZ h N bb σ 0 w + ∑ k ∈ Finset.range N,
    rho h k t • (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w)

lemma sum_rho_eq {h : ℝ} (hh : 0 < h) (N : ℕ) (D : ℕ → EuclideanSpace ℝ (Fin d))
    (hD : ∀ j, N ≤ j → D j = 0) (k : ℕ) (t : ℝ≥0) (h1 : (k : ℝ) * h ≤ t)
    (h2 : (t : ℝ) ≤ ((k : ℝ) + 1) * h) :
    ∑ j ∈ Finset.range N, rho h j t • D j = ∑ j ∈ Finset.range k, D j + rho h k t • D k := by
  have hext : ∑ j ∈ Finset.range N, rho h j t • D j =
      ∑ j ∈ Finset.range (N + k + 1), rho h j t • D j := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j hj hjN => ?_
    simp only [Finset.mem_range, not_lt] at hjN
    rw [hD j hjN, smul_zero]
  rw [hext, show N + k + 1 = (k + 1) + N by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hz : ∑ x ∈ Finset.range N, rho h (k + 1 + x) t • D (k + 1 + x) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [rho_eq_zero hh, zero_smul]
    calc (t : ℝ) ≤ ((k : ℝ) + 1) * h := h2
      _ ≤ ((k + 1 + j : ℕ) : ℝ) * h := by
        gcongr; push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  rw [hz, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [rho_eq_one hh, one_smul]
  simp only [Finset.mem_range] at hj
  calc ((j : ℝ) + 1) * h ≤ (k : ℝ) * h := by
        gcongr; exact_mod_cast hj
    _ ≤ t := h1

section interp

variable (h : ℝ) (N : ℕ)
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

lemma chainZ_incr_zero (j : ℕ) (hj : N ≤ j) (w) :
    chainZ h N bb σ (j + 1) w - chainZ h N bb σ j w = 0 := by
  rw [chainZ_succ_of_le _ _ _ _ j hj, sub_self]

lemma chainX_eq (hh : 0 < h) (k : ℕ) (t : ℝ≥0) (h1 : (k : ℝ) * h ≤ t)
    (h2 : (t : ℝ) ≤ ((k : ℝ) + 1) * h) (w) :
    chainX h N bb σ t w = chainZ h N bb σ k w +
      rho h k t • (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w) := by
  unfold chainX
  rw [sum_rho_eq hh N (fun j => chainZ h N bb σ (j + 1) w - chainZ h N bb σ j w)
    (fun j hj => chainZ_incr_zero h N bb σ j hj w) k t h1 h2,
    Finset.sum_range_sub (fun j => chainZ h N bb σ j w)]
  abel

lemma chainX_grid (hh : 0 < h) (k : ℕ) (w) :
    chainX h N bb σ (gridT h k) w = chainZ h N bb σ k w := by
  have hg : ((gridT h k : ℝ≥0) : ℝ) = k * h := by
    simp [gridT, Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ k * h)]
  rw [chainX_eq h N bb σ hh k (gridT h k) (by rw [hg]) (by rw [hg]; nlinarith),
    rho_eq_zero hh (by rw [hg]), zero_smul, add_zero]

lemma measurable_chainX (hbb : ∀ t, Measurable fun x => bb (t, x))
    (hσ : ∀ t, Measurable fun x => σ (t, x)) :
    Measurable (fun z : ℝ≥0 × (EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool)) =>
      chainX h N bb σ z.1 z.2) := by
  unfold chainX
  refine ((measurable_chainZ h N bb σ hbb hσ 0).comp measurable_snd).add ?_
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((continuous_rho h k).measurable.comp measurable_fst).smul
    (((measurable_chainZ h N bb σ hbb hσ _).comp measurable_snd).sub
      ((measurable_chainZ h N bb σ hbb hσ _).comp measurable_snd))

lemma continuous_chainX (w) : Continuous (fun t => chainX h N bb σ t w) := by
  unfold chainX
  exact continuous_const.add (continuous_finset_sum _ fun k _ =>
    (continuous_rho h k).smul continuous_const)

/-- `X_r` does not depend on the noise at indices `j ≥ m` once `r ≤ m h`. -/
lemma chainX_update (hh : 0 < h) (m : ℕ) (r : ℝ≥0) (hr : (r : ℝ) ≤ m * h)
    (x : EuclideanSpace ℝ (Fin d)) (ε : Fin N → Fin d → Bool) (j : Fin N) (hj : m ≤ j.val)
    (v : Fin d → Bool) :
    chainX h N bb σ r (x, Function.update ε j v) = chainX h N bb σ r (x, ε) := by
  unfold chainX
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < m
  · rw [chainZ_update h N bb σ (k + 1) x ε j (by omega), chainZ_update h N bb σ k x ε j (by omega)]
  · rw [rho_eq_zero hh, zero_smul, zero_smul]
    calc (r : ℝ) ≤ m * h := hr
      _ ≤ k * h := by gcongr; exact_mod_cast not_lt.mp hk

end interp

/-! ### deterministic increment bounds -/

section bounds

variable {h : ℝ} {N : ℕ}
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : ℝ}

lemma chainZ_incr_le (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (k : ℕ) (w) :
    ‖chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w‖ ≤
      Real.sqrt h * (M + Real.sqrt (M * d)) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (ha (0, 0))
  by_cases hk : k < N
  · rw [chainZ_succ_of_lt _ _ _ _ k hk, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hh0.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_add]
    have hhsh : h ≤ Real.sqrt h := by
      have h1 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
      have h2 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh1
      nlinarith [Real.sqrt_nonneg h]
    exact add_le_add (mul_le_mul hhsh (hb _) (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_noise_le _ _ (hσσ _) (hσs _) (ha _) _) (Real.sqrt_nonneg _))
  · rw [chainZ_succ_of_le _ _ _ _ k (not_lt.mp hk), sub_self, norm_zero]
    positivity

lemma chainX_sub_chainZ_le (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (k : ℕ) (t : ℝ≥0) (h1 : (k : ℝ) * h ≤ t)
    (h2 : (t : ℝ) ≤ ((k : ℝ) + 1) * h) (w) :
    ‖chainX h N bb σ t w - chainZ h N bb σ k w‖ ≤ Real.sqrt h * (M + Real.sqrt (M * d)) ∧
    ‖chainX h N bb σ t w - chainZ h N bb σ (k + 1) w‖ ≤ Real.sqrt h * (M + Real.sqrt (M * d)) := by
  have hi := chainZ_incr_le (N := N) hσσ hσs ha hb hh0 hh1 k w
  rw [chainX_eq h N bb σ hh0 k t h1 h2]
  have r0 := rho_nonneg h k t
  have r1 := rho_le_one h k t
  constructor
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r0]
    exact (mul_le_of_le_one_left (norm_nonneg _) r1).trans hi
  · have : chainZ h N bb σ k w + rho h k t • (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w) -
        chainZ h N bb σ (k + 1) w =
        (1 - rho h k t) • -(chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w) := by
      rw [smul_neg, sub_smul, one_smul]; abel
    rw [this, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hi

end bounds

end EthierKurtz.EX

-- ===== EXChainMP =====

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} {C : ℝ} (h : ∀ x, |g x| ≤ C) : |∫ x, g x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := g)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this

/-- the generator at time `t` -/
noncomputable def genG
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffusionOperator (fun x => a (t, x)) (fun x => bb (t, x)) f z

lemma genG_eq_const (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :
    genG a bb f t z = diffusionOperator (fun _ => a (t, z)) (fun _ => bb (t, z)) f z := rfl

lemma continuous_genG {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous bb) :
    Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => genG a bb f z.1 z.2) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD1c : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv (by norm_num)
  simp only [genG_eq_const, diffusionOperator_const_eq hf2]
  refine Continuous.add (continuous_const.mul (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_)) ?_
  · refine Continuous.mul ?_ ?_
    · exact (PiLp.continuous_apply 2 _ i).comp (ha.clm_apply continuous_const)
    · exact ((hD2c.comp continuous_snd).clm_apply continuous_const).clm_apply continuous_const
  · exact (hD1c.comp continuous_snd).clm_apply hb

lemma genG_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ z, ‖a z‖ ≤ M) → (∀ z, ‖bb z‖ ≤ M) → ∀ t z, |genG a bb f t z| ≤ CG := by
  obtain ⟨C, hC0, hC⟩ := deriv_entry_bounds hf hfc
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨(1 / 2) * ((d : ℝ) ^ 2 * (M * C)) + d * (M * C), by positivity, ?_⟩
  intro a bb ha hb t z
  rw [genG_eq_const, diffusionOperator_const_eq hf2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, (a (t, z) (EuclideanSpace.single j 1)) i *
          fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
        ≤ ∑ i : Fin d, ∑ j : Fin d, M * C := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          refine mul_le_mul ?_ (hC z i j).2 (abs_nonneg _) hM
          have h1 := PiLp.norm_apply_le (a (t, z) (EuclideanSpace.single j 1)) i
          rw [Real.norm_eq_abs] at h1
          refine h1.trans (((a (t, z)).le_opNorm _).trans ?_)
          rw [EuclideanSpace.norm_single, norm_one, mul_one]; exact ha _
      _ = (d : ℝ) ^ 2 * (M * C) := by simp; ring
  · rw [vec_eq_sum (bb (t, z)), map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |fderiv ℝ f z ((bb (t, z)) i • EuclideanSpace.single i 1)| ≤ ∑ _i : Fin d, M * C := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
          refine mul_le_mul ?_ (hC z i i).1 (abs_nonneg _) hM
          have h1 := PiLp.norm_apply_le (bb (t, z)) i
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (hb _)
      _ = d * (M * C) := by simp

/-- discrete martingale-problem identity for the chain, up to `O(h^{3/2})` per step -/
lemma chain_mp_discrete {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ z u, σ z (σ z u) = a z u) → (∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) →
      (∀ z, ‖a z‖ ≤ M) → (∀ z, ‖bb z‖ ≤ M) → Continuous a → Continuous bb →
      (∀ t, Measurable fun x => σ (t, x)) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (N m n : ℕ), m ≤ n → n ≤ N →
      ∀ (H : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) → ℝ), Measurable H →
      ∀ B : ℝ, (∀ w, |H w| ≤ B) →
      (∀ x ε (j : Fin N), m ≤ j.val → ∀ v, H (x, Function.update ε j v) = H (x, ε)) →
      |∫ w, (f (chainZ h N bb σ n w) - f (chainZ h N bb σ m w) -
          ∑ k ∈ Finset.Ico m n, h * genG a bb f (gridT h k) (chainZ h N bb σ k w)) * H w
          ∂(μ.prod (unifS d N))| ≤ ((n - m : ℕ) : ℝ) * (C * (h * Real.sqrt h)) * B := by
  obtain ⟨C, hC0, hC⟩ := one_step hf hfc hM
  obtain ⟨CG, hCG0, hCG⟩ := genG_bound hf hfc hM
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  refine ⟨C, hC0, ?_⟩
  intro a bb σ hσσ hσs ha hb hac hbc hσm μ _ h hh0 hh1 N m n hmn hnN H hHm B hHb hHinv
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hHb (0, fun _ _ => true))
  have hbm : ∀ t, Measurable fun x => bb (t, x) := fun t =>
    (hbc.comp (Continuous.prodMk_right t)).measurable
  have hZm := measurable_chainZ h N bb σ hbm hσm
  have hGc := continuous_genG hf hac hbc (f := f)
  have hGm : ∀ k, Measurable fun w => genG a bb f (gridT h k) (chainZ h N bb σ k w) := fun k =>
    (hGc.comp (Continuous.prodMk_right (gridT h k))).measurable.comp (hZm k)
  have hfZ : ∀ k, Measurable fun w => f (chainZ h N bb σ k w) := fun k =>
    hf.continuous.measurable.comp (hZm k)
  have hfb : ∀ x, |f x| ≤ Cf := fun x => by simpa using hCf x
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  -- integrability of the one-step terms
  have hstep_int : ∀ k, Integrable (fun w => (f (chainZ h N bb σ (k + 1) w) -
      f (chainZ h N bb σ k w) - h * genG a bb f (gridT h k) (chainZ h N bb σ k w)) * H w)
      (μ.prod (unifS d N)) := by
    intro k
    refine Integrable.of_bound (((((hfZ _).sub (hfZ _)).sub ((hGm k).const_mul h)).mul
      hHm).aestronglyMeasurable) ((Cf + Cf + h * CG) * B) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hHb w) (abs_nonneg _)
      (add_nonneg (add_nonneg hCf0 hCf0) (mul_nonneg hh0.le hCG0))
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) ?_)
    rw [abs_mul, abs_of_pos hh0]
    exact mul_le_mul_of_nonneg_left (hCG _ _ ha hb _ _) hh0.le
  -- one step
  have hstep : ∀ k, m ≤ k → (hkN : k < N) → |∫ w, (f (chainZ h N bb σ (k + 1) w) -
      f (chainZ h N bb σ k w) - h * genG a bb f (gridT h k) (chainZ h N bb σ k w)) * H w
      ∂(μ.prod (unifS d N))| ≤ C * (h * Real.sqrt h) * B := by
    intro k hmk hkN
    have hsm : Measurable (fun w => (f (chainZ h N bb σ (k + 1) w) -
      f (chainZ h N bb σ k w) - h * genG a bb f (gridT h k) (chainZ h N bb σ k w)) * H w) :=
      (((hfZ _).sub (hfZ _)).sub ((hGm k).const_mul h)).mul hHm
    rw [integral_avg_update μ _ hsm ((Cf + Cf + h * CG) * B) (fun w => by
      have := (hstep_int k).1; rw [abs_mul]
      refine mul_le_mul ?_ (hHb w) (abs_nonneg _)
        (add_nonneg (add_nonneg hCf0 hCf0) (mul_nonneg hh0.le hCG0))
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) ?_)
      rw [abs_mul, abs_of_pos hh0]
      exact mul_le_mul_of_nonneg_left (hCG _ _ ha hb _ _) hh0.le) ⟨k, hkN⟩]
    have hpt : ∀ w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool),
        |avgV (fun v => (f (chainZ h N bb σ (k + 1) (w.1, Function.update w.2 ⟨k, hkN⟩ v)) -
          f (chainZ h N bb σ k (w.1, Function.update w.2 ⟨k, hkN⟩ v)) -
          h * genG a bb f (gridT h k) (chainZ h N bb σ k (w.1, Function.update w.2 ⟨k, hkN⟩ v))) *
          H (w.1, Function.update w.2 ⟨k, hkN⟩ v))| ≤ C * (h * Real.sqrt h) * B := by
      rintro ⟨x, ε⟩
      simp only
      simp_rw [chainZ_succ_update h N bb σ k hkN x ε,
        chainZ_update h N bb σ k x ε ⟨k, hkN⟩ le_rfl, hHinv x ε ⟨k, hkN⟩ hmk]
      set z := chainZ h N bb σ k (x, ε)
      have e : avgV (fun v => (f (z + h • bb (gridT h k, z) +
          Real.sqrt h • σ (gridT h k, z) (sgnv v)) - f z - h * genG a bb f (gridT h k) z) *
          H (x, ε)) = H (x, ε) * (avgV (fun v => f (z + h • bb (gridT h k, z) +
          Real.sqrt h • σ (gridT h k, z) (sgnv v))) - f z - h * genG a bb f (gridT h k) z) := by
        rw [show (fun v => (f (z + h • bb (gridT h k, z) +
            Real.sqrt h • σ (gridT h k, z) (sgnv v)) - f z - h * genG a bb f (gridT h k) z) *
            H (x, ε)) = fun v => H (x, ε) * f (z + h • bb (gridT h k, z) +
            Real.sqrt h • σ (gridT h k, z) (sgnv v)) - H (x, ε) * (f z + h * genG a bb f (gridT h k) z)
            from funext fun v => by ring, avgV_sub, avgV_smul, avgV_const]
        ring
      rw [e, abs_mul, mul_comm]
      refine mul_le_mul ?_ (hHb _) (abs_nonneg _) (by positivity)
      rw [genG_eq_const]
      exact hC h hh0 hh1 z _ _ _ (hσσ _) (hσs _) (ha _) (hb _)
    exact abs_integral_le_of_abs_le hpt
  -- telescoping
  have htel : ∀ w, f (chainZ h N bb σ n w) - f (chainZ h N bb σ m w) -
      ∑ k ∈ Finset.Ico m n, h * genG a bb f (gridT h k) (chainZ h N bb σ k w) =
      ∑ k ∈ Finset.Ico m n, (f (chainZ h N bb σ (k + 1) w) -
        f (chainZ h N bb σ k w) - h * genG a bb f (gridT h k) (chainZ h N bb σ k w)) := by
    intro w
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, ← ih (by omega)]
      ring
  simp_rw [htel, Finset.sum_mul]
  rw [integral_finset_sum _ fun k _ => hstep_int k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.Ico m n, |∫ w, (f (chainZ h N bb σ (k + 1) w) -
        f (chainZ h N bb σ k w) - h * genG a bb f (gridT h k) (chainZ h N bb σ k w)) * H w
        ∂(μ.prod (unifS d N))| ≤ ∑ k ∈ Finset.Ico m n, C * (h * Real.sqrt h) * B :=
        Finset.sum_le_sum fun k hk => by
          simp only [Finset.mem_Ico] at hk
          exact hstep k hk.1 (by omega)
    _ = ((n - m : ℕ) : ℝ) * (C * (h * Real.sqrt h)) * B := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

end EthierKurtz.EX

-- ===== EXMoment =====

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

/-- averaged second and fourth powers of `S + u` for a symmetric perturbation `u` -/
lemma avg_quadratic (S : EuclideanSpace ℝ (Fin d)) (u : (Fin d → Bool) → EuclideanSpace ℝ (Fin d))
    (hu : ∀ v, u (flipAll v) = - u v) {c2 : ℝ} (hc : ∀ v, ‖u v‖ ^ 2 ≤ c2) :
    avgV (fun v => ‖S + u v‖ ^ 2) ≤ ‖S‖ ^ 2 + c2 := by
  have e : ∀ v, ‖S + u v‖ ^ 2 = ‖S‖ ^ 2 + 2 * ⟪S, u v⟫ + ‖u v‖ ^ 2 := fun v =>
    norm_add_sq_real S (u v)
  simp_rw [e]
  rw [avgV_add, avgV_add, avgV_const, avgV_smul,
    avgV_odd (fun v => ⟪S, u v⟫) (fun v => by rw [hu, inner_neg_right])]
  have := avgV_mono _ _ hc
  rw [avgV_const] at this
  linarith

lemma avg_quartic (S : EuclideanSpace ℝ (Fin d)) (u : (Fin d → Bool) → EuclideanSpace ℝ (Fin d))
    (hu : ∀ v, u (flipAll v) = - u v) {c2 : ℝ} (hc : ∀ v, ‖u v‖ ^ 2 ≤ c2) :
    avgV (fun v => ‖S + u v‖ ^ 4) ≤ ‖S‖ ^ 4 + 6 * ‖S‖ ^ 2 * c2 + c2 ^ 2 := by
  have e : ∀ v, ‖S + u v‖ ^ 4 = (‖S‖ ^ 2) ^ 2 +
      (2 * (‖S‖ ^ 2) * (2 * ⟪S, u v⟫) + 2 * (2 * ⟪S, u v⟫) * ‖u v‖ ^ 2) +
      ((2 * ⟪S, u v⟫) ^ 2 + 2 * ‖S‖ ^ 2 * ‖u v‖ ^ 2 + (‖u v‖ ^ 2) ^ 2) := fun v => by
    rw [show ‖S + u v‖ ^ 4 = (‖S + u v‖ ^ 2) ^ 2 by ring, norm_add_sq_real S (u v)]; ring
  simp_rw [e]
  rw [avgV_add, avgV_add, avgV_const,
    avgV_odd _ (fun v => by rw [hu, inner_neg_right, norm_neg]; ring)]
  have hcs : ∀ v, (2 * ⟪S, u v⟫) ^ 2 ≤ 4 * ‖S‖ ^ 2 * c2 := fun v => by
    have h1 : |⟪S, u v⟫| ≤ ‖S‖ * ‖u v‖ := abs_real_inner_le_norm _ _
    have h2 : ⟪S, u v⟫ ^ 2 ≤ ‖S‖ ^ 2 * ‖u v‖ ^ 2 := by
      calc ⟪S, u v⟫ ^ 2 = |⟪S, u v⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖S‖ * ‖u v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = _ := mul_pow _ _ 2
    have h3 := mul_le_mul_of_nonneg_left (hc v) (sq_nonneg ‖S‖)
    nlinarith
  have hb : ∀ v, (2 * ⟪S, u v⟫) ^ 2 + 2 * ‖S‖ ^ 2 * ‖u v‖ ^ 2 + (‖u v‖ ^ 2) ^ 2 ≤
      6 * ‖S‖ ^ 2 * c2 + c2 ^ 2 := fun v => by
    have h1 := hcs v
    have h2 := mul_le_mul_of_nonneg_left (hc v) (sq_nonneg ‖S‖)
    have h3 : (‖u v‖ ^ 2) ^ 2 ≤ c2 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hc v) 2
    nlinarith
  have := avgV_mono _ _ hb
  rw [avgV_const] at this
  linarith

section eta

variable (h : ℝ) (N : ℕ)
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

/-- martingale increment of the chain -/
noncomputable def chainEta (k : ℕ) (w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool)) :
    EuclideanSpace ℝ (Fin d) :=
  chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w -
    (if k < N then h • bb (gridT h k, chainZ h N bb σ k w) else 0)

lemma chainEta_update (k : ℕ) (hk : k < N) (x : EuclideanSpace ℝ (Fin d))
    (ε : Fin N → Fin d → Bool) (v : Fin d → Bool) :
    chainEta h N bb σ k (x, Function.update ε ⟨k, hk⟩ v) =
      Real.sqrt h • σ (gridT h k, chainZ h N bb σ k (x, ε)) (sgnv v) := by
  simp only [chainEta, if_pos hk]
  rw [chainZ_succ_update h N bb σ k hk x ε v, chainZ_update h N bb σ k x ε ⟨k, hk⟩ le_rfl]
  abel

lemma chainEta_self (k : ℕ) (hk : k < N) (w) :
    chainEta h N bb σ k w = Real.sqrt h • σ (gridT h k, chainZ h N bb σ k w) (sgnv (w.2 ⟨k, hk⟩)) := by
  simp only [chainEta, if_pos hk]
  rw [chainZ_succ_of_lt h N bb σ k hk]
  abel

lemma chainEta_of_le (k : ℕ) (hk : N ≤ k) (w) : chainEta h N bb σ k w = 0 := by
  simp only [chainEta, if_neg (not_lt.mpr hk)]
  rw [chainZ_succ_of_le h N bb σ k hk]; simp

lemma chainEta_update_ge (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ε : Fin N → Fin d → Bool)
    (j : Fin N) (hj : k + 1 ≤ j.val) (v : Fin d → Bool) :
    chainEta h N bb σ k (x, Function.update ε j v) = chainEta h N bb σ k (x, ε) := by
  simp only [chainEta]
  rw [chainZ_update h N bb σ (k + 1) x ε j hj, chainZ_update h N bb σ k x ε j (by omega)]

lemma measurable_chainEta (hbb : ∀ t, Measurable fun x => bb (t, x))
    (hσ : ∀ t, Measurable fun x => σ (t, x)) (k : ℕ) : Measurable (chainEta h N bb σ k) := by
  have hZ := measurable_chainZ h N bb σ hbb hσ
  unfold chainEta
  refine ((hZ _).sub (hZ _)).sub ?_
  split_ifs
  · exact (Measurable.comp (g := fun x => bb (gridT h k, x)) (f := chainZ h N bb σ k) (hbb _)
      (hZ k)).const_smul h
  · exact measurable_const

/-- partial sums of martingale increments -/
noncomputable def chainS (m n : ℕ) (w : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Ico m n, chainEta h N bb σ k w

end eta

section moments

variable {h : ℝ} {N : ℕ}
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : ℝ}

lemma norm_chainEta_sq_le (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M) (hh0 : 0 < h) (k : ℕ) (w) :
    ‖chainEta h N bb σ k w‖ ^ 2 ≤ h * (M * d) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (ha (0, 0))
  by_cases hk : k < N
  · rw [chainEta_self h N bb σ k hk, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hh0.le]
    refine mul_le_mul_of_nonneg_left ?_ hh0.le
    have := norm_noise_le _ _ (hσσ (gridT h k, chainZ h N bb σ k w)) (hσs _) (ha _) (w.2 ⟨k, hk⟩)
    calc ‖σ (gridT h k, chainZ h N bb σ k w) (sgnv (w.2 ⟨k, hk⟩))‖ ^ 2 ≤ (Real.sqrt (M * d)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = M * d := Real.sq_sqrt (by positivity)
  · rw [chainEta_of_le h N bb σ k (not_lt.mp hk), norm_zero]
    have : 0 ≤ h * (M * d) := by positivity
    simpa using this

lemma chainS_update_ge (m n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ε : Fin N → Fin d → Bool)
    (j : Fin N) (hj : n ≤ j.val) (v : Fin d → Bool) :
    chainS h N bb σ m n (x, Function.update ε j v) = chainS h N bb σ m n (x, ε) := by
  unfold chainS
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  exact chainEta_update_ge h N bb σ k x ε j (by omega) v

/-- second and fourth moments of the martingale part -/
lemma chainS_moments (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M)
    (hbm : ∀ t, Measurable fun x => bb (t, x)) (hσm : ∀ t, Measurable fun x => σ (t, x))
    (hh0 : 0 < h) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (m : ℕ) :
    ∀ n, m ≤ n →
      ∫ w, ‖chainS h N bb σ m n w‖ ^ 2 ∂(μ.prod (unifS d N)) ≤ ((n - m : ℕ) : ℝ) * (h * (M * d)) ∧
      ∫ w, ‖chainS h N bb σ m n w‖ ^ 4 ∂(μ.prod (unifS d N)) ≤
        3 * ((n - m : ℕ) : ℝ) ^ 2 * (h * (M * d)) ^ 2 := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (ha (0, 0))
  set c2 := h * (M * d) with hc2
  have hc20 : 0 ≤ c2 := by positivity
  have hEm := measurable_chainEta h N bb σ hbm hσm
  have hSm : ∀ n, Measurable (chainS h N bb σ m n) := fun n =>
    Finset.measurable_sum _ fun k _ => hEm k
  -- uniform bound on the partial sums
  have hSb : ∀ n w, ‖chainS h N bb σ m n w‖ ≤ n * Real.sqrt c2 := by
    intro n w
    refine (norm_sum_le _ _).trans ?_
    have hE : ∀ k, ‖chainEta h N bb σ k w‖ ≤ Real.sqrt c2 := fun k =>
      Real.le_sqrt_of_sq_le (norm_chainEta_sq_le hσσ hσs ha hh0 k w)
    calc ∑ k ∈ Finset.Ico m n, ‖chainEta h N bb σ k w‖ ≤ ∑ k ∈ Finset.Ico m n, Real.sqrt c2 :=
          Finset.sum_le_sum fun k _ => hE k
      _ = (n - m : ℕ) * Real.sqrt c2 := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ n * Real.sqrt c2 := by gcongr; exact_mod_cast Nat.sub_le n m
  have hint : ∀ n (p : ℕ), Integrable (fun w => ‖chainS h N bb σ m n w‖ ^ p)
      (μ.prod (unifS d N)) := fun n p =>
    Integrable.of_bound ((hSm n).norm.pow_const p).aestronglyMeasurable ((n * Real.sqrt c2) ^ p)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSb n w) p)
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp [chainS]
  | succ n hmn ih =>
    obtain ⟨ih2, ih4⟩ := ih
    have hcast : ((n + 1 - m : ℕ) : ℝ) = ((n - m : ℕ) : ℝ) + 1 := by
      rw [show n + 1 - m = (n - m) + 1 by omega]; push_cast; ring
    rw [hcast]
    by_cases hnN : n < N
    · have hSsucc : ∀ w, chainS h N bb σ m (n + 1) w =
          chainS h N bb σ m n w + chainEta h N bb σ n w := fun w => by
        simp only [chainS]; rw [Finset.sum_Ico_succ_top hmn]
      have hav : ∀ (Φ : EuclideanSpace ℝ (Fin d) → ℝ), Measurable Φ → ∀ CΦ : ℝ,
          (∀ w, |Φ (chainS h N bb σ m (n + 1) w)| ≤ CΦ) →
          ∫ w, Φ (chainS h N bb σ m (n + 1) w) ∂(μ.prod (unifS d N)) =
          ∫ w, avgV (fun v => Φ (chainS h N bb σ m n w +
            Real.sqrt h • σ (gridT h n, chainZ h N bb σ n w) (sgnv v))) ∂(μ.prod (unifS d N)) := by
        intro Φ hΦ CΦ hCΦ
        rw [integral_avg_update μ (fun w => Φ (chainS h N bb σ m (n + 1) w)) (hΦ.comp (hSm _)) CΦ
          hCΦ ⟨n, hnN⟩]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        obtain ⟨x, ε⟩ := w
        simp only
        congr 1; funext v
        rw [hSsucc, chainS_update_ge m n x ε ⟨n, hnN⟩ le_rfl v,
          chainEta_update h N bb σ n hnN x ε v]
      have hu : ∀ w, (∀ v, (fun v => Real.sqrt h • σ (gridT h n, chainZ h N bb σ n w) (sgnv v))
          (flipAll v) = - (fun v => Real.sqrt h • σ (gridT h n, chainZ h N bb σ n w) (sgnv v)) v) ∧
          ∀ v, ‖Real.sqrt h • σ (gridT h n, chainZ h N bb σ n w) (sgnv v)‖ ^ 2 ≤ c2 := by
        intro w
        refine ⟨fun v => by simp [sgnv_flipAll], fun v => ?_⟩
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hh0.le, hc2]
        refine mul_le_mul_of_nonneg_left ?_ hh0.le
        have := norm_noise_le _ _ (hσσ (gridT h n, chainZ h N bb σ n w)) (hσs _) (ha _) v
        calc ‖σ (gridT h n, chainZ h N bb σ n w) (sgnv v)‖ ^ 2 ≤ (Real.sqrt (M * d)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) this 2
          _ = M * d := Real.sq_sqrt (by positivity)
      have hbound : ∀ (p : ℕ) w, |‖chainS h N bb σ m (n + 1) w‖ ^ p| ≤ ((↑(n + 1) : ℝ) * Real.sqrt c2) ^ p :=
        fun p w => by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hSb _ w) p
      constructor
      · rw [hav (fun x => ‖x‖ ^ 2) (continuous_norm.pow 2).measurable _ (hbound 2)]
        calc ∫ w, avgV (fun v => ‖chainS h N bb σ m n w +
              Real.sqrt h • σ (gridT h n, chainZ h N bb σ n w) (sgnv v)‖ ^ 2) ∂(μ.prod (unifS d N))
            ≤ ∫ w, (‖chainS h N bb σ m n w‖ ^ 2 + c2) ∂(μ.prod (unifS d N)) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_)
                ((hint n 2).add (integrable_const _)) (ae_of_all _ fun w => ?_)
              · exact (avgV_const (d := d) (0:ℝ)).symm.le.trans (avgV_mono _ _ fun v => by positivity)
              · exact avg_quadratic _ _ (hu w).1 (hu w).2
          _ = ∫ w, ‖chainS h N bb σ m n w‖ ^ 2 ∂(μ.prod (unifS d N)) + c2 := by
              rw [integral_add (hint n 2) (integrable_const _)]; simp
          _ ≤ (((n - m : ℕ) : ℝ) + 1) * c2 := by nlinarith
      · rw [hav (fun x => ‖x‖ ^ 4) (continuous_norm.pow 4).measurable _ (hbound 4)]
        calc ∫ w, avgV (fun v => ‖chainS h N bb σ m n w +
              Real.sqrt h • σ (gridT h n, chainZ h N bb σ n w) (sgnv v)‖ ^ 4) ∂(μ.prod (unifS d N))
            ≤ ∫ w, (‖chainS h N bb σ m n w‖ ^ 4 + 6 * ‖chainS h N bb σ m n w‖ ^ 2 * c2 + c2 ^ 2)
                ∂(μ.prod (unifS d N)) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_)
                (((hint n 4).add (((hint n 2).const_mul 6).mul_const c2)).add (integrable_const _))
                (ae_of_all _ fun w => ?_)
              · exact (avgV_const (d := d) (0:ℝ)).symm.le.trans (avgV_mono _ _ fun v => by positivity)
              · exact avg_quartic _ _ (hu w).1 (hu w).2
          _ = ∫ w, ‖chainS h N bb σ m n w‖ ^ 4 ∂(μ.prod (unifS d N)) +
                6 * (∫ w, ‖chainS h N bb σ m n w‖ ^ 2 ∂(μ.prod (unifS d N))) * c2 + c2 ^ 2 := by
              rw [integral_add ?_ (integrable_const _), integral_add (hint n 4) ?_,
                integral_mul_const, integral_const_mul]
              · simp
              · exact ((hint n 2).const_mul 6).mul_const c2
              · exact (hint n 4).add (((hint n 2).const_mul 6).mul_const c2)
          _ ≤ 3 * (((n - m : ℕ) : ℝ) + 1) ^ 2 * c2 ^ 2 := by
              have h6 : 6 * (∫ w, ‖chainS h N bb σ m n w‖ ^ 2 ∂(μ.prod (unifS d N))) * c2 ≤
                  6 * (((n - m : ℕ) : ℝ) * c2) * c2 := by gcongr
              have hnm : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
    · -- frozen: the increment vanishes
      have hSsucc : ∀ w, chainS h N bb σ m (n + 1) w = chainS h N bb σ m n w := fun w => by
        simp only [chainS]
        rw [Finset.sum_Ico_succ_top hmn, chainEta_of_le h N bb σ n (not_lt.mp hnN), add_zero]
      simp_rw [hSsucc]
      have hnm : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor
      · nlinarith
      · nlinarith

end moments

lemma rpow_aux {r x h : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : r * h ≤ x) (hh : 0 < h) :
    r * Real.sqrt h ≤ Real.sqrt x := by
  have h1 : r ≤ Real.sqrt r := by
    rw [Real.le_sqrt hr0 hr0]; nlinarith
  calc r * Real.sqrt h ≤ Real.sqrt r * Real.sqrt h := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (r * h) := (Real.sqrt_mul hr0 h).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

lemma quartic_sum_le (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z), sq_nonneg (x + y - 2 * z),
    mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz, sq_nonneg (x ^ 2 - y ^ 2),
    sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - z ^ 2), mul_nonneg (mul_nonneg hx hy) hz,
    sq_nonneg (x * y - y * z), sq_nonneg (x * y - x * z), sq_nonneg (x * z - y * z)]

lemma quartic_two_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  nlinarith [sq_nonneg (x - y), mul_nonneg hx hy, sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y),
    mul_nonneg (mul_nonneg hx hy) (sq_nonneg (x - y))]

lemma sub_telescope {E : Type*} [AddCommGroup E] (F : ℕ → E) {m n : ℕ} (hmn : m ≤ n) :
    F n - F m = ∑ k ∈ Finset.Ico m n, (F (k + 1) - F k) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [Finset.sum_Ico_succ_top hmn, ← ih]; abel

section xmoment

variable {h : ℝ} {N : ℕ}
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : ℝ}

lemma chainZ_sub_le (hb : ∀ z, ‖bb z‖ ≤ M) (hh0 : 0 < h) (m n : ℕ) (hmn : m ≤ n) (w) :
    ‖chainZ h N bb σ n w - chainZ h N bb σ m w‖ ≤
      ((n - m : ℕ) : ℝ) * h * M + ‖chainS h N bb σ m n w‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hb (0, 0))
  have htel : chainZ h N bb σ n w - chainZ h N bb σ m w =
      ∑ k ∈ Finset.Ico m n, (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w) := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih => rw [Finset.sum_Ico_succ_top hmn, ← ih]; abel
  have hsplit : ∀ k, chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w =
      (if k < N then h • bb (gridT h k, chainZ h N bb σ k w) else 0) + chainEta h N bb σ k w := by
    intro k; simp only [chainEta]; abel
  simp_rw [htel, hsplit]
  rw [Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Ico m n, ‖(if k < N then h • bb (gridT h k, chainZ h N bb σ k w) else 0)‖
      ≤ ∑ k ∈ Finset.Ico m n, h * M := Finset.sum_le_sum fun k _ => by
        split_ifs
        · rw [norm_smul, Real.norm_of_nonneg hh0.le]; exact mul_le_mul_of_nonneg_left (hb _) hh0.le
        · simp; positivity
    _ = ((n - m : ℕ) : ℝ) * h * M := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

lemma rho_eq_cell {h : ℝ} (hh : 0 < h) {k : ℕ} {τ : ℝ≥0} (h1 : (k : ℝ) * h ≤ τ)
    (h2 : (τ : ℝ) ≤ ((k : ℝ) + 1) * h) : rho h k τ = (τ : ℝ) / h - k := by
  have a1 : (k : ℝ) ≤ τ / h := by rw [le_div_iff₀ hh]; exact h1
  have a2 : (τ : ℝ) / h ≤ k + 1 := by rw [div_le_iff₀ hh]; exact h2
  simp only [rho]
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

lemma chainZ_moment4 (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M)
    (hbm : ∀ t, Measurable fun x => bb (t, x)) (hσm : ∀ t, Measurable fun x => σ (t, x))
    (hh0 : 0 < h) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (m n : ℕ) (hmn : m ≤ n) :
    ∫ w, ‖chainZ h N bb σ n w - chainZ h N bb σ m w‖ ^ 4 ∂(μ.prod (unifS d N)) ≤
      8 * (((n - m : ℕ) : ℝ) * h * M) ^ 4 + 8 * (3 * ((n - m : ℕ) : ℝ) ^ 2 * (h * (M * d)) ^ 2) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (ha (0, 0))
  have hmom := (chainS_moments (N := N) hσσ hσs ha hbm hσm hh0 μ m n hmn).2
  have hZm := measurable_chainZ h N bb σ hbm hσm
  have hEm := measurable_chainEta h N bb σ hbm hσm
  have hSm : Measurable (chainS h N bb σ m n) := Finset.measurable_sum _ fun k _ => hEm k
  set L : ℝ := ((n - m : ℕ) : ℝ) * h * M with hL
  have hL0 : 0 ≤ L := by positivity
  have hSb : ∀ w, ‖chainS h N bb σ m n w‖ ≤ n * Real.sqrt (h * (M * d)) := by
    intro w
    refine (norm_sum_le _ _).trans ?_
    have hE : ∀ k, ‖chainEta h N bb σ k w‖ ≤ Real.sqrt (h * (M * d)) := fun k =>
      Real.le_sqrt_of_sq_le (norm_chainEta_sq_le hσσ hσs ha hh0 k w)
    calc ∑ k ∈ Finset.Ico m n, ‖chainEta h N bb σ k w‖ ≤ ∑ k ∈ Finset.Ico m n, Real.sqrt (h * (M * d)) :=
          Finset.sum_le_sum fun k _ => hE k
      _ = (n - m : ℕ) * Real.sqrt (h * (M * d)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ n * Real.sqrt (h * (M * d)) := by gcongr; exact_mod_cast Nat.sub_le n m
  have hSi : Integrable (fun w => ‖chainS h N bb σ m n w‖ ^ 4) (μ.prod (unifS d N)) :=
    Integrable.of_bound (hSm.norm.pow_const 4).aestronglyMeasurable ((n * Real.sqrt (h * (M * d))) ^ 4)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSb w) 4)
  have hpt : ∀ w, ‖chainZ h N bb σ n w - chainZ h N bb σ m w‖ ^ 4 ≤
      8 * (L ^ 4 + ‖chainS h N bb σ m n w‖ ^ 4) := fun w =>
    (pow_le_pow_left₀ (norm_nonneg _) (chainZ_sub_le hb hh0 m n hmn w) 4).trans
      (quartic_two_le _ _ hL0 (norm_nonneg _))
  have hZi : Integrable (fun w => ‖chainZ h N bb σ n w - chainZ h N bb σ m w‖ ^ 4)
      (μ.prod (unifS d N)) :=
    Integrable.mono' (((integrable_const (L ^ 4)).add hSi).const_mul 8)
      (((hZm n).sub (hZm m)).norm.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt w)
  calc ∫ w, ‖chainZ h N bb σ n w - chainZ h N bb σ m w‖ ^ 4 ∂(μ.prod (unifS d N))
      ≤ ∫ w, 8 * (L ^ 4 + ‖chainS h N bb σ m n w‖ ^ 4) ∂(μ.prod (unifS d N)) :=
        integral_mono hZi (((integrable_const (L ^ 4)).add hSi).const_mul 8) hpt
    _ = 8 * L ^ 4 + 8 * ∫ w, ‖chainS h N bb σ m n w‖ ^ 4 ∂(μ.prod (unifS d N)) := by
        rw [integral_const_mul, integral_add (integrable_const _) hSi]; simp; ring
    _ ≤ _ := by linarith

/-- fourth-moment bound for the interpolated chain at scales `≤ 1` -/
lemma chainX_moment4 (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M)
    (hbm : ∀ t, Measurable fun x => bb (t, x)) (hσm : ∀ t, Measurable fun x => σ (t, x))
    (hh0 : 0 < h) (hh1 : h ≤ 1) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (s t : ℝ≥0) (hst : s ≤ t) (ht1 : (t : ℝ) - s ≤ 1) :
    ∫ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ^ 4 ∂(μ.prod (unifS d N)) ≤
      27 * (2 * (M + Real.sqrt (M * d)) ^ 4 + 8 * M ^ 4 + 24 * (M * d) ^ 2) * ((t : ℝ) - s) ^ 2 := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (ha (0, 0))
  set c1 := M + Real.sqrt (M * d) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  have hD : ∀ k w, ‖chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w‖ ≤ Real.sqrt h * c1 :=
    fun k w => chainZ_incr_le hσσ hσs ha hb hh0 hh1 k w
  have hts : (0 : ℝ) ≤ t - s := by have : (s : ℝ) ≤ t := hst; linarith
  have hXm := measurable_chainX h N bb σ hbm hσm
  have hXt : ∀ τ, Measurable (chainX h N bb σ τ) := fun τ =>
    hXm.comp (measurable_const.prodMk measurable_id)
  have hXi : Integrable (fun w => ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ^ 4)
      (μ.prod (unifS d N)) := by
    have hb' : ∀ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ≤ N * (Real.sqrt h * c1) := by
      intro w
      have e : chainX h N bb σ t w - chainX h N bb σ s w = ∑ k ∈ Finset.range N,
          (rho h k t - rho h k s) • (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w) := by
        simp only [chainX, sub_smul, Finset.sum_sub_distrib]; abel
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range N, ‖(rho h k t - rho h k s) •
            (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w)‖
          ≤ ∑ k ∈ Finset.range N, Real.sqrt h * c1 := Finset.sum_le_sum fun k _ => by
            rw [norm_smul, Real.norm_eq_abs]
            have h1 : |rho h k t - rho h k s| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [rho_nonneg h k t, rho_le_one h k t, rho_nonneg h k s,
                rho_le_one h k s]
            exact (mul_le_mul h1 (hD k w) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        _ = N * (Real.sqrt h * c1) := by simp
    exact Integrable.of_bound (((hXt t).sub (hXt s)).norm.pow_const 4).aestronglyMeasurable
      ((N * (Real.sqrt h * c1)) ^ 4) (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb' w) 4)
  set ks := ⌊(s : ℝ) / h⌋₊
  set kt := ⌊(t : ℝ) / h⌋₊
  have hks1 : (ks : ℝ) * h ≤ s := by
    have := Nat.floor_le (by positivity : (0:ℝ) ≤ s / h); rwa [le_div_iff₀ hh0] at this
  have hks2 : (s : ℝ) < ((ks : ℝ) + 1) * h := by
    have := Nat.lt_floor_add_one ((s : ℝ) / h); rwa [div_lt_iff₀ hh0] at this
  have hkt1 : (kt : ℝ) * h ≤ t := by
    have := Nat.floor_le (by positivity : (0:ℝ) ≤ t / h); rwa [le_div_iff₀ hh0] at this
  have hkt2 : (t : ℝ) < ((kt : ℝ) + 1) * h := by
    have := Nat.lt_floor_add_one ((t : ℝ) / h); rwa [div_lt_iff₀ hh0] at this
  have hkk : ks ≤ kt := Nat.floor_le_floor (div_le_div_of_nonneg_right (by exact_mod_cast hst) hh0.le)
  have hA : (Real.sqrt ((t : ℝ) - s) * c1) ^ 4 = c1 ^ 4 * ((t : ℝ) - s) ^ 2 := by
    rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hts]; ring
  rcases hkk.eq_or_lt with heq | hlt
  · -- same cell
    have hpt : ∀ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ≤ Real.sqrt ((t : ℝ) - s) * c1 := by
      intro w
      rw [chainX_eq h N bb σ hh0 ks t (by rw [heq]; exact hkt1) (by rw [heq]; exact hkt2.le),
        chainX_eq h N bb σ hh0 ks s hks1 hks2.le, rho_eq_cell hh0 (by rw [heq]; exact hkt1)
        (by rw [heq]; exact hkt2.le), rho_eq_cell hh0 hks1 hks2.le]
      rw [show chainZ h N bb σ ks w + ((t : ℝ) / h - ks) •
          (chainZ h N bb σ (ks + 1) w - chainZ h N bb σ ks w) -
          (chainZ h N bb σ ks w + ((s : ℝ) / h - ks) •
          (chainZ h N bb σ (ks + 1) w - chainZ h N bb σ ks w)) =
          (((t : ℝ) - s) / h) • (chainZ h N bb σ (ks + 1) w - chainZ h N bb σ ks w) by
        rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; field_simp; ring]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hr1 : ((t : ℝ) - s) / h ≤ 1 := by
        rw [div_le_one hh0]; rw [← heq] at hkt2; nlinarith
      calc ((t : ℝ) - s) / h * ‖chainZ h N bb σ (ks + 1) w - chainZ h N bb σ ks w‖
          ≤ ((t : ℝ) - s) / h * (Real.sqrt h * c1) :=
            mul_le_mul_of_nonneg_left (hD ks w) (by positivity)
        _ = (((t : ℝ) - s) / h * Real.sqrt h) * c1 := by ring
        _ ≤ Real.sqrt ((t : ℝ) - s) * c1 := by
            refine mul_le_mul_of_nonneg_right (rpow_aux (by positivity) hr1 ?_ hh0) hc10
            rw [div_mul_cancel₀ _ hh0.ne']
    calc ∫ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ^ 4 ∂(μ.prod (unifS d N))
        ≤ ∫ w, c1 ^ 4 * ((t : ℝ) - s) ^ 2 ∂(μ.prod (unifS d N)) := by
          refine integral_mono hXi (integrable_const _) fun w => ?_
          rw [← hA]; exact pow_le_pow_left₀ (norm_nonneg _) (hpt w) 4
      _ = c1 ^ 4 * ((t : ℝ) - s) ^ 2 := by simp
      _ ≤ _ := by
          have : c1 ^ 4 ≤ 27 * (2 * c1 ^ 4 + 8 * M ^ 4 + 24 * (M * d) ^ 2) := by
            nlinarith [pow_nonneg hc10 4, pow_nonneg hM 4, sq_nonneg (M * d)]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  · -- several cells
    have hks1' : ((ks + 1 : ℕ) : ℝ) * h ≤ kt * h := by
      gcongr; exact_mod_cast hlt
    push_cast at hks1'
    have hpt1 : ∀ w, ‖chainX h N bb σ t w - chainZ h N bb σ kt w‖ ≤ Real.sqrt ((t : ℝ) - s) * c1 := by
      intro w
      rw [chainX_eq h N bb σ hh0 kt t hkt1 hkt2.le, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (rho_nonneg _ _ _)]
      refine (mul_le_mul_of_nonneg_left (hD kt w) (rho_nonneg _ _ _)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (rpow_aux (rho_nonneg _ _ _) (rho_le_one _ _ _) ?_ hh0) hc10
      rw [rho_eq_cell hh0 hkt1 hkt2.le, sub_mul, div_mul_cancel₀ _ hh0.ne']
      linarith
    have hpt2 : ∀ w, ‖chainZ h N bb σ (ks + 1) w - chainX h N bb σ s w‖ ≤
        Real.sqrt ((t : ℝ) - s) * c1 := by
      intro w
      rw [chainX_eq h N bb σ hh0 ks s hks1 hks2.le]
      rw [show chainZ h N bb σ (ks + 1) w - (chainZ h N bb σ ks w + rho h ks s •
          (chainZ h N bb σ (ks + 1) w - chainZ h N bb σ ks w)) =
          (1 - rho h ks s) • (chainZ h N bb σ (ks + 1) w - chainZ h N bb σ ks w) by
        rw [sub_smul, one_smul]; abel]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [rho_le_one h ks s])]
      refine (mul_le_mul_of_nonneg_left (hD ks w) (by linarith [rho_le_one h ks s])).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (rpow_aux (by linarith [rho_le_one h ks s])
        (by linarith [rho_nonneg h ks s]) ?_ hh0) hc10
      rw [rho_eq_cell hh0 hks1 hks2.le, sub_mul, sub_mul, div_mul_cancel₀ _ hh0.ne', one_mul]
      nlinarith
    have hpt : ∀ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ^ 4 ≤
        27 * (2 * (c1 ^ 4 * ((t : ℝ) - s) ^ 2) +
          ‖chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w‖ ^ 4) := by
      intro w
      have e : chainX h N bb σ t w - chainX h N bb σ s w =
          (chainX h N bb σ t w - chainZ h N bb σ kt w) +
          (chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w) +
          (chainZ h N bb σ (ks + 1) w - chainX h N bb σ s w) := by abel
      have h1 : ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ≤ Real.sqrt ((t : ℝ) - s) * c1 +
          ‖chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w‖ + Real.sqrt ((t : ℝ) - s) * c1 := by
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (hpt1 w) le_rfl)) (hpt2 w))
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans ?_
      refine (quartic_sum_le _ _ _ (by positivity) (norm_nonneg _) (by positivity)).trans ?_
      rw [hA]; linarith
    have hmid := chainZ_moment4 (N := N) hσσ hσs ha hb hbm hσm hh0 μ (ks + 1) kt hlt
    have hZm := measurable_chainZ h N bb σ hbm hσm
    have hmidi : Integrable (fun w => ‖chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w‖ ^ 4)
        (μ.prod (unifS d N)) := by
      refine Integrable.of_bound (((hZm _).sub (hZm _)).norm.pow_const 4).aestronglyMeasurable
        ((kt * (Real.sqrt h * c1)) ^ 4) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
      have htel : chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w =
          ∑ k ∈ Finset.Ico (ks + 1) kt, (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w) := by
        exact sub_telescope (fun k => chainZ h N bb σ k w) hlt
      rw [htel]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.Ico (ks + 1) kt, ‖chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w‖
          ≤ ∑ k ∈ Finset.Ico (ks + 1) kt, Real.sqrt h * c1 := Finset.sum_le_sum fun k _ => hD k w
        _ = (kt - (ks + 1) : ℕ) * (Real.sqrt h * c1) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ kt * (Real.sqrt h * c1) := by gcongr; exact_mod_cast Nat.sub_le _ _
    have hL : ((kt - (ks + 1) : ℕ) : ℝ) * h ≤ (t : ℝ) - s := by
      have e : (((kt - (ks + 1) : ℕ) : ℝ)) * h = kt * h - ((ks : ℝ) + 1) * h := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e]; linarith
    have hL0 : (0 : ℝ) ≤ ((kt - (ks + 1) : ℕ) : ℝ) * h := by positivity
    have hL1 : ((kt - (ks + 1) : ℕ) : ℝ) * h ≤ 1 := hL.trans ht1
    have hmid' : ∫ w, ‖chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w‖ ^ 4 ∂(μ.prod (unifS d N)) ≤
        (8 * M ^ 4 + 24 * (M * d) ^ 2) * ((t : ℝ) - s) ^ 2 := by
      refine hmid.trans ?_
      set L := ((kt - (ks + 1) : ℕ) : ℝ) * h
      have e1 : (((kt - (ks + 1) : ℕ) : ℝ) * h * M) ^ 4 = L ^ 4 * M ^ 4 := by ring
      have e2 : 3 * ((kt - (ks + 1) : ℕ) : ℝ) ^ 2 * (h * (M * d)) ^ 2 = 3 * L ^ 2 * (M * d) ^ 2 := by
        ring
      rw [e1, e2]
      have hL4 : L ^ 4 ≤ L ^ 2 := by
        have h1 : L ^ 2 ≤ 1 := pow_le_one₀ hL0 hL1
        calc L ^ 4 = L ^ 2 * L ^ 2 := by ring
          _ ≤ L ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
          _ = L ^ 2 := mul_one _
      have hL2 : L ^ 2 ≤ ((t : ℝ) - s) ^ 2 := pow_le_pow_left₀ hL0 hL 2
      nlinarith [pow_nonneg hM 4, sq_nonneg (M * d), mul_le_mul_of_nonneg_right hL4 (pow_nonneg hM 4)]
    calc ∫ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ^ 4 ∂(μ.prod (unifS d N))
        ≤ ∫ w, 27 * (2 * (c1 ^ 4 * ((t : ℝ) - s) ^ 2) +
          ‖chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w‖ ^ 4) ∂(μ.prod (unifS d N)) :=
          integral_mono hXi (((integrable_const _).add hmidi).const_mul 27) hpt
      _ = 27 * (2 * (c1 ^ 4 * ((t : ℝ) - s) ^ 2) +
          ∫ w, ‖chainZ h N bb σ kt w - chainZ h N bb σ (ks + 1) w‖ ^ 4 ∂(μ.prod (unifS d N))) := by
          rw [integral_const_mul, integral_add (integrable_const _) hmidi]; simp
      _ ≤ _ := by nlinarith

end xmoment

end EthierKurtz.EX

-- ===== EXLimit =====

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EthierKurtz.EX

variable {d : ℕ}

lemma measurable_time_comp {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) :
    Measurable (fun p : ℝ × Ω => G p.1 (X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => X p.1.toNNReal p.2) :=
    hX.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  exact hGm.comp (measurable_fst.prodMk h1)

/-- Fubini for the time integral in the martingale-problem functional -/
lemma integral_time_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ)
    (hHb : ∀ w, |H w| ≤ CH) (s t : ℝ) (hst : s ≤ t) :
    ∫ w, (∫ u in s..t, G u (X u.toNNReal w)) * H w ∂P =
      ∫ u in Set.Ioc s t, ∫ w, G u (X u.toNNReal w) * H w ∂P := by
  have hm := measurable_time_comp X hX G hGm
  have hF : Integrable (Function.uncurry fun (w : Ω) (u : ℝ) => G u (X u.toNNReal w) * H w)
      (P.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound ?_ (CG * CH) (ae_of_all _ fun p => ?_)
    · exact ((hm.comp measurable_swap).mul (hHm.comp measurable_fst)).aestronglyMeasurable
    · obtain ⟨w, u⟩ := p
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) (le_trans (abs_nonneg _) (hGb 0 0))
  rw [← integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hst, integral_mul_const]

/-- convergence of the time-integral term under finite-dimensional convergence -/
lemma tendsto_time_integral {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (s t : ℝ) (hst : s ≤ t) :
    Tendsto (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (∫ u in s..t, G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCG0 : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  have hHmX : ∀ n, Measurable (fun w => ∏ i, hh i (X n (r i) w)) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp ((hX n).comp (measurable_const.prodMk measurable_id))
  have hHmY : Measurable (fun w => ∏ i, hh i (Y (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hY.comp (measurable_const.prodMk measurable_id))
  rw [show (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ u in Set.Ioc s t, ∫ w, G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => integral_time_swap (P n) (X n) (hX n) G hGm CG hGb _ (hHmX n) CH
        (fun w => hHb _) s t hst]
  rw [integral_time_swap Q Y hY G hGm CG hGb _ hHmY CH (fun w => hHb _) s t hst]
  refine tendsto_integral_of_dominated_convergence (fun _ => CG * CH) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
  · -- measurability in `u`
    have hm := measurable_time_comp (X n) (hX n) G hGm
    have : Measurable (Function.uncurry fun (u : ℝ) (w : Ωs n) =>
        G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)) :=
      hm.mul ((hHmX n).comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := P n)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ w, |G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)| ∂P n ≤ ∫ w, CG * CH ∂P n :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun w => by
              simp only [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0)
      _ = CG * CH := by simp
  · -- finite-dimensional convergence at times `(u, r)`
    let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => G u (x 0) * ∏ i, hh i (x i.succ), by
          refine ((hGc u).comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
          exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (CG * CH)) (fun x y => by
          simp only [ContinuousMap.coe_mk, Real.dist_eq]
          refine (abs_sub _ _).trans ?_
          have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
              |G u (z 0) * ∏ i, hh i (z i.succ)| ≤ CG * CH := fun z => by
            rw [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0
          linarith [h1 x, h1 y])
    have := hfdd (k + 1) (Fin.cons u.toNNReal r) F
    simpa [F, Fin.cons_zero, Fin.cons_succ] using this

lemma measurable_time_integral {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (s t : ℝ) (hst : s ≤ t) :
    StronglyMeasurable (fun w => ∫ u in s..t, G u (X u.toNNReal w)) := by
  have hm := measurable_time_comp X hX G hGm
  simp_rw [intervalIntegral.integral_of_le hst]
  exact hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc s t))

lemma abs_time_integral_le (g : ℝ → ℝ) (CG : ℝ) (hg : ∀ u, |g u| ≤ CG) (s t : ℝ) (hst : s ≤ t) :
    |∫ u in s..t, g u| ≤ CG * (t - s) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := g) (C := CG)
    (fun u _ => by rw [Real.norm_eq_abs]; exact hg u)
  have e : |t - s| = t - s := abs_of_nonneg (sub_nonneg.mpr hst)
  rw [Real.norm_eq_abs, e] at this; exact this

lemma integrable_mp_integrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Integrable (fun w => (f (X t w) - f (X s w) -
      ∫ u in (s : ℝ)..(t : ℝ), G u (X u.toNNReal w)) * H w) P := by
  have hXt : ∀ τ, Measurable (X τ) := fun τ => hX.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound ?_ ((Cf + Cf + CG * ((t : ℝ) - s)) * CH) (ae_of_all _ fun w => ?_)
  · refine AEStronglyMeasurable.mul ?_ hHm.aestronglyMeasurable
    refine ((hf.measurable.comp (hXt t)).sub (hf.measurable.comp (hXt s))).aestronglyMeasurable.sub ?_
    exact (measurable_time_integral X hX G hGm s t hst).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hCH : 0 ≤ CH := le_trans (abs_nonneg _) (hHb w)
    refine mul_le_mul_of_nonneg_right ?_ hCH |>.trans' (mul_le_mul_of_nonneg_left (hHb w) (abs_nonneg _))
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) ?_)
    exact abs_time_integral_le _ CG (fun u => hGb _ _) s t hst

/-- convergence of a single-time term under finite-dimensional convergence -/
lemma tendsto_point_term {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (τ : ℝ≥0) :
    Tendsto (fun n => ∫ w, f (X n τ w) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, f (Y τ w) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => f (x 0) * ∏ i, hh i (x i.succ), by
        refine (hf.comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
        exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (Cf * CH)) (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        refine (abs_sub _ _).trans ?_
        have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
            |f (z 0) * ∏ i, hh i (z i.succ)| ≤ Cf * CH := fun z => by
          rw [abs_mul]; exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0
        linarith [h1 x, h1 y])
  have := hfdd (k + 1) (Fin.cons τ r) F
  simpa [F, Fin.cons_zero, Fin.cons_succ] using this


lemma mp_integral_split {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hZ : Measurable (fun z : ℝ≥0 × Ω => Z z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (Z t w) - f (Z s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
        ∏ i, hh i (Z (r i) w) ∂ρ =
      ∫ w, f (Z t w) * ∏ i, hh i (Z (r i) w) ∂ρ - ∫ w, f (Z s w) * ∏ i, hh i (Z (r i) w) ∂ρ -
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) * ∏ i, hh i (Z (r i) w) ∂ρ := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHm : Measurable (fun w => ∏ i, hh i (Z (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hZ.comp (measurable_const.prodMk measurable_id))
  have hZt : ∀ τ, Measurable (Z τ) := fun τ => hZ.comp (measurable_const.prodMk measurable_id)
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  have hi : ∀ τ, Integrable (fun w => f (Z τ w) * ∏ i, hh i (Z (r i) w)) ρ := fun τ =>
    Integrable.of_bound ((hf.measurable.comp (hZt τ)).mul hHm).aestronglyMeasurable (Cf * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0)
  have hj : Integrable (fun w => (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
      ∏ i, hh i (Z (r i) w)) ρ :=
    Integrable.of_bound (((measurable_time_integral Z hZ G hGm s t hst').aestronglyMeasurable).mul
      hHm.aestronglyMeasurable) (CG * ((t : ℝ) - s) * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_time_integral_le _ CG (fun u => hGb _ _) s t hst') (hHb _)
          (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) (hGb 0 0)) (sub_nonneg.mpr hst')))
  simp_rw [sub_mul]
  rw [integral_sub ?_ hj, integral_sub (hi t) (hi s)]
  exact (hi t).sub (hi s)

/-- convergence of the full martingale-problem functional -/
lemma tendsto_mp_functional {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (f (Y t w) - f (Y s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  rw [show (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => mp_integral_split (P n) (X n) (hX n) G hGm CG hGb f hf Cf hfb s t hst k r hh,
      mp_integral_split Q Y hY G hGm CG hGb f hf Cf hfb s t hst k r hh]
  refine ((tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh t).sub
    (tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh s)).sub ?_
  exact tendsto_time_integral P X hX Q Y hY hfdd G hGm hGc CG hGb k r hh s t hst'

end EthierKurtz.EX

-- ===== EXChainCont =====

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

/-- uniform continuity of a continuous function vanishing outside `ℝ × K`, on `[0,T] × E` -/
lemma unif_cont_vanish (G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hG : Continuous G)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hz : ∀ u x, x ∉ K → G (u, x) = 0)
    (T : ℝ) : ∀ η > 0, ∃ δ > 0, ∀ u u' x x', u ∈ Set.Icc 0 T → u' ∈ Set.Icc 0 T →
      |u - u'| ≤ δ → ‖x - x'‖ ≤ δ → |G (u, x) - G (u', x')| ≤ η := by
  intro η hη
  set S := Set.Icc (0 : ℝ) T ×ˢ Metric.cthickening 1 K
  have hS : IsCompact S := isCompact_Icc.prod (hK.cthickening)
  have huc := hS.uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc η hη
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun u u' x x' hu hu' hd hx => ?_⟩
  have hδ2 : min (δ / 2) (1 / 2) < δ := (min_le_left _ _).trans_lt (by linarith)
  by_cases hxK : x ∈ Metric.cthickening 1 K
  · by_cases hx'K : x' ∈ Metric.cthickening 1 K
    · have := hδ' (u, x) ⟨hu, hxK⟩ (u', x') ⟨hu', hx'K⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
        exact max_lt (hd.trans_lt hδ2) (hx.trans_lt hδ2))
      rw [Real.dist_eq] at this; exact this.le
    · -- then `x ∉ K`
      have hxK' : x ∉ K := by
        intro hxK0
        apply hx'K
        refine Metric.mem_cthickening_of_dist_le x' x 1 K hxK0 ?_
        rw [dist_eq_norm, norm_sub_rev]; linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]
      have hx'K' : x' ∉ K := fun h => hx'K (Metric.self_subset_cthickening K h)
      rw [hz _ _ hxK', hz _ _ hx'K', sub_zero, abs_zero]; exact hη.le
  · have hxK' : x ∉ K := fun h => hxK (Metric.self_subset_cthickening K h)
    have hx'K' : x' ∉ K := by
      intro hx'K0
      apply hxK
      refine Metric.mem_cthickening_of_dist_le x x' 1 K hx'K0 ?_
      rw [dist_eq_norm]; linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]
    rw [hz _ _ hxK', hz _ _ hx'K', sub_zero, abs_zero]; exact hη.le

lemma genG_eq_zero_of_notMem {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ tsupport f) : genG a bb f t x = 0 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : x ∉ tsupport (fderiv ℝ f) := fun h => hx (tsupport_fderiv_subset ℝ h)
  have h2 : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h =>
    hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  rw [genG_eq_const, diffusionOperator_const_eq hf2, image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport h2]
  simp

lemma integral_Ico_sum (g : ℝ → ℝ) (hg : Continuous g) (h : ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∫ u in (m * h)..(n * h), g u = ∑ k ∈ Finset.Ico m n, ∫ u in (k * h)..((k + 1) * h), g u := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ← ih, intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    push_cast; ring_nf

lemma riemann_compare (g : ℝ → ℝ) (hg : Continuous g) (CG : ℝ) (hgb : ∀ u, |g u| ≤ CG)
    {h : ℝ} (hh : 0 < h) (m n : ℕ) (hmn : m ≤ n) (s t : ℝ) (hs : s ≤ m * h) (hs' : m * h - s ≤ h)
    (ht : t ≤ n * h) (ht' : n * h - t ≤ h) (c : ℕ → ℝ) (η' : ℝ)
    (hc : ∀ k, m ≤ k → k < n → ∀ u ∈ Set.Icc ((k : ℝ) * h) ((k + 1) * h), |g u - c k| ≤ η') :
    |(∫ u in s..t, g u) - ∑ k ∈ Finset.Ico m n, h * c k| ≤ 2 * CG * h + ((n - m : ℕ) : ℝ) * h * η' := by
  have hii : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have hsplit : ∫ u in s..t, g u = (∫ u in s..(m * h), g u) + (∫ u in (m * h)..(n * h), g u) +
      ∫ u in (n * h)..t, g u := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  rw [hsplit, integral_Ico_sum g hg h m n hmn]
  have hb1 : |∫ u in s..(m * h), g u| ≤ CG * h := by
    have := abs_time_integral_le g CG hgb s (m * h) hs
    exact this.trans (mul_le_mul_of_nonneg_left hs' (le_trans (abs_nonneg _) (hgb 0)))
  have hb2 : |∫ u in (n * h)..t, g u| ≤ CG * h := by
    rw [intervalIntegral.integral_symm, abs_neg]
    have := abs_time_integral_le g CG hgb t (n * h) ht
    exact this.trans (mul_le_mul_of_nonneg_left ht' (le_trans (abs_nonneg _) (hgb 0)))
  have hb3 : |∑ k ∈ Finset.Ico m n, (∫ u in (k * h)..((k + 1) * h), g u) -
      ∑ k ∈ Finset.Ico m n, h * c k| ≤ ((n - m : ℕ) : ℝ) * h * η' := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Ico m n, |(∫ u in (k * h)..((k + 1) * h), g u) - h * c k|
        ≤ ∑ k ∈ Finset.Ico m n, h * η' := Finset.sum_le_sum fun k hk => by
          simp only [Finset.mem_Ico] at hk
          have e : (∫ u in (k * h)..((k + 1) * h), g u) - h * c k =
              ∫ u in (k * h)..((k + 1) * h), (g u - c k) := by
            rw [intervalIntegral.integral_sub (hii _ _) intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [e]
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) * h)
            (b := ((k : ℝ) + 1) * h) (f := fun u => g u - c k) (C := η') (fun u hu => by
              rw [Real.norm_eq_abs]
              rw [Set.uIoc_of_le (by nlinarith)] at hu
              exact hc k hk.1 hk.2 u ⟨hu.1.le, hu.2⟩)
          rw [Real.norm_eq_abs] at this
          refine this.trans (le_of_eq ?_)
          rw [show ((k : ℝ) + 1) * h - k * h = h by ring, abs_of_pos hh]; ring
      _ = ((n - m : ℕ) : ℝ) * h * η' := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  calc |(∫ u in s..(m * h), g u) + ∑ k ∈ Finset.Ico m n, (∫ u in (k * h)..((k + 1) * h), g u) +
        (∫ u in (n * h)..t, g u) - ∑ k ∈ Finset.Ico m n, h * c k|
      ≤ |∫ u in s..(m * h), g u| + |∑ k ∈ Finset.Ico m n, (∫ u in (k * h)..((k + 1) * h), g u) -
        ∑ k ∈ Finset.Ico m n, h * c k| + |∫ u in (n * h)..t, g u| := by
        have e : (∫ u in s..(m * h), g u) + ∑ k ∈ Finset.Ico m n, (∫ u in (k * h)..((k + 1) * h), g u) +
          (∫ u in (n * h)..t, g u) - ∑ k ∈ Finset.Ico m n, h * c k =
          (∫ u in s..(m * h), g u) + (∑ k ∈ Finset.Ico m n, (∫ u in (k * h)..((k + 1) * h), g u) -
          ∑ k ∈ Finset.Ico m n, h * c k) + (∫ u in (n * h)..t, g u) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ CG * h + ((n - m : ℕ) : ℝ) * h * η' + CG * h := add_le_add (add_le_add hb1 hb3) hb2
    _ = 2 * CG * h + ((n - m : ℕ) : ℝ) * h * η' := by ring

lemma floor_cell {h : ℝ} (hh : 0 < h) (s : ℝ) (hs : 0 ≤ s) :
    (⌊s / h⌋₊ : ℝ) * h ≤ s ∧ s ≤ ((⌊s / h⌋₊ : ℝ) + 1) * h := by
  have h1 := Nat.floor_le (div_nonneg hs hh.le)
  have h2 := Nat.lt_floor_add_one (s / h)
  constructor
  · calc (⌊s / h⌋₊ : ℝ) * h ≤ s / h * h := mul_le_mul_of_nonneg_right h1 hh.le
      _ = s := div_mul_cancel₀ s hh.ne'
  · calc s = s / h * h := (div_mul_cancel₀ s hh.ne').symm
      _ ≤ ((⌊s / h⌋₊ : ℝ) + 1) * h := mul_le_mul_of_nonneg_right h2.le hh.le

lemma continuous_genG_real {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous bb) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => genG a bb f p.1.toNNReal p.2) := by
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1.toNNReal, p.2)) :=
    (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd
  have h2 := (continuous_genG hf ha hb (f := f)).comp h1
  refine h2.congr fun p => ?_
  rfl

set_option maxHeartbeats 1600000 in
/-- continuous-time approximate martingale problem for the interpolated chain -/
lemma chain_mp_cont_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {M : ℝ} (hM : 0 ≤ M)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hσσ : ∀ z u, σ z (σ z u) = a z u) (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫)
    (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M) (hac : Continuous a) (hbc : Continuous bb)
    (hσm : ∀ t, Measurable fun x => σ (t, x))
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ η' > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ δ →
      ∀ N : ℕ, (t : ℝ) + 1 ≤ N * h →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      |∫ w, (f (chainX h N bb σ t w) - f (chainX h N bb σ s w) -
          ∫ u in (s : ℝ)..(t : ℝ), genG a bb f u.toNNReal (chainX h N bb σ u.toNNReal w)) *
          ∏ i, hh i (chainX h N bb σ (r i) w) ∂(μ.prod (unifS d N))| ≤
        C' * Real.sqrt h + (∏ i, ‖hh i‖) * ((t : ℝ) + 1) * η' := by
  obtain ⟨C, hC0, hC⟩ := chain_mp_discrete hf hfc hM
  obtain ⟨CG, hCG0, hCG⟩ := genG_bound hf hfc hM
  obtain ⟨Lf, hLf⟩ := hf.lipschitzWith_of_hasCompactSupport hfc (n := ∞) (by simp)
  set c1 : ℝ := M + Real.sqrt (M * d) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hT0 : (0 : ℝ) ≤ t := t.2
  have hS0 : (0 : ℝ) ≤ s := s.2
  have hst' : (s : ℝ) ≤ t := hst
  refine ⟨CH * (((t : ℝ) + 1) * C + 2 * (Lf : ℝ) * c1 + 2 * CG), by positivity, ?_⟩
  intro η' hη'
  have hGfc := continuous_genG_real hf hac hbc (f := f)
  obtain ⟨δ0, hδ0, hδ0'⟩ := unif_cont_vanish _ hGfc (tsupport f) hfc
    (fun u x hx => genG_eq_zero_of_notMem hf a bb _ x hx) ((t : ℝ) + 1) η' hη'
  refine ⟨min δ0 ((δ0 / (c1 + 1)) ^ 2), by positivity, ?_⟩
  intro h hh0 hh1 hδ N hN μ _
  have hhδ0 : h ≤ δ0 := hδ.trans (min_le_left _ _)
  have hsqrt : Real.sqrt h * c1 ≤ δ0 := by
    have h1 : Real.sqrt h ≤ δ0 / (c1 + 1) := by
      calc Real.sqrt h ≤ Real.sqrt ((δ0 / (c1 + 1)) ^ 2) := Real.sqrt_le_sqrt (hδ.trans (min_le_right _ _))
        _ = δ0 / (c1 + 1) := Real.sqrt_sq (by positivity)
    calc Real.sqrt h * c1 ≤ δ0 / (c1 + 1) * c1 := mul_le_mul_of_nonneg_right h1 hc10
      _ ≤ δ0 / (c1 + 1) * (c1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ0 := div_mul_cancel₀ _ (by positivity)
  have hhsq : h ≤ Real.sqrt h := by
    have := Real.sqrt_le_sqrt hh1
    rw [Real.sqrt_one] at this
    calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh0.le).symm
      _ ≤ Real.sqrt h * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = Real.sqrt h := mul_one _
  -- indices
  obtain ⟨hs1, hs2⟩ := floor_cell hh0 s hS0
  obtain ⟨ht1, ht2⟩ := floor_cell hh0 t hT0
  set m := ⌊(s : ℝ) / h⌋₊ + 1 with hm
  set n := ⌊(t : ℝ) / h⌋₊ + 1 with hn
  have hmn : m ≤ n := by
    have : ⌊(s : ℝ) / h⌋₊ ≤ ⌊(t : ℝ) / h⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right hst' hh0.le)
    omega
  have hmR : (m : ℝ) = ⌊(s : ℝ) / h⌋₊ + 1 := by rw [hm]; push_cast; ring
  have hnR : (n : ℝ) = ⌊(t : ℝ) / h⌋₊ + 1 := by rw [hn]; push_cast; ring
  have hnh : (n : ℝ) * h ≤ t + 1 := by rw [hnR]; nlinarith
  have hnN : n ≤ N := by
    have : (n : ℝ) ≤ N := le_of_mul_le_mul_right (hnh.trans hN) hh0
    exact_mod_cast this
  have hnmh : ((n - m : ℕ) : ℝ) * h ≤ t + 1 := by
    have : ((n - m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
    nlinarith
  -- the test function
  set H : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) → ℝ :=
    fun w => ∏ i, hh i (chainX h N bb σ (r i) w) with hHdef
  have hbm : ∀ t, Measurable fun x => bb (t, x) := fun t =>
    (hbc.comp (Continuous.prodMk_right t)).measurable
  have hXm := measurable_chainX h N bb σ hbm hσm
  have hXt : ∀ τ, Measurable (chainX h N bb σ τ) := fun τ =>
    hXm.comp (measurable_const.prodMk measurable_id)
  have hHm : Measurable H := Finset.measurable_prod _ fun i _ =>
    (hh i).continuous.measurable.comp (hXt (r i))
  have hHb : ∀ w, |H w| ≤ CH := by
    intro w
    rw [hHdef, Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHinv : ∀ x ε (j : Fin N), m ≤ j.val → ∀ v, H (x, Function.update ε j v) = H (x, ε) := by
    intro x ε j hj v
    simp only [hHdef]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [chainX_update h N bb σ hh0 m (r i) ?_ x ε j hj v]
    calc ((r i : ℝ)) ≤ s := hr i
      _ ≤ (⌊(s : ℝ) / h⌋₊ + 1) * h := hs2
      _ = m * h := by rw [hmR]
  -- discrete estimate
  have hdisc := hC a bb σ hσσ hσs ha hb hac hbc hσm μ h hh0 hh1 N m n hmn hnN H hHm CH hHb hHinv
  -- pointwise comparison
  set D : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) → ℝ := fun w =>
    f (chainZ h N bb σ n w) - f (chainZ h N bb σ m w) -
      ∑ k ∈ Finset.Ico m n, h * genG a bb f (gridT h k) (chainZ h N bb σ k w) with hD
  set MP : EuclideanSpace ℝ (Fin d) × (Fin N → Fin d → Bool) → ℝ := fun w =>
    f (chainX h N bb σ t w) - f (chainX h N bb σ s w) -
      ∫ u in (s : ℝ)..(t : ℝ), genG a bb f u.toNNReal (chainX h N bb σ u.toNNReal w) with hMP
  have hpt : ∀ w, |MP w - D w| ≤ 2 * (Lf : ℝ) * (Real.sqrt h * c1) + 2 * CG * h + (t + 1) * η' := by
    intro w
    have hft : |f (chainX h N bb σ t w) - f (chainZ h N bb σ n w)| ≤ Lf * (Real.sqrt h * c1) := by
      have := hLf.dist_le_mul (chainX h N bb σ t w) (chainZ h N bb σ n w)
      rw [Real.dist_eq, dist_eq_norm] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ Lf.2)
      exact (chainX_sub_chainZ_le hσσ hσs ha hb hh0 hh1 _ t ht1 ht2 w).2
    have hfs : |f (chainX h N bb σ s w) - f (chainZ h N bb σ m w)| ≤ Lf * (Real.sqrt h * c1) := by
      have := hLf.dist_le_mul (chainX h N bb σ s w) (chainZ h N bb σ m w)
      rw [Real.dist_eq, dist_eq_norm] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ Lf.2)
      exact (chainX_sub_chainZ_le hσσ hσs ha hb hh0 hh1 _ s hs1 hs2 w).2
    have hgc : Continuous fun u : ℝ => genG a bb f u.toNNReal (chainX h N bb σ u.toNNReal w) :=
      (hGfc.comp (continuous_id.prodMk ((continuous_chainX h N bb σ w).comp continuous_real_toNNReal))).congr
        fun u => rfl
    have hri := riemann_compare (fun u : ℝ => genG a bb f u.toNNReal (chainX h N bb σ u.toNNReal w)) hgc CG
      (fun u => hCG a bb ha hb _ _) hh0 m n hmn s t
      (by rw [hmR]; exact hs2) (by rw [hmR]; linarith)
      (by rw [hnR]; exact ht2) (by rw [hnR]; linarith)
      (fun k => genG a bb f (gridT h k) (chainZ h N bb σ k w)) η' (by
        intro k hk1 hk2 u hu
        have hk2' : ((k : ℝ) + 1) * h ≤ n * h := by
          have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk2
          nlinarith
        have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
        have hcl := chainX_sub_chainZ_le (N := N) (bb := bb) hσσ hσs ha hb hh0 hh1 k u.toNNReal
          (by rw [Real.coe_toNNReal _ hu0]; exact hu.1) (by rw [Real.coe_toNNReal _ hu0]; exact hu.2) w
        have m1 : u ∈ Set.Icc (0:ℝ) ((t : ℝ) + 1) := ⟨hu0, by linarith [hu.2]⟩
        have m2 : (k : ℝ) * h ∈ Set.Icc (0:ℝ) ((t : ℝ) + 1) := ⟨by positivity, by nlinarith⟩
        have m3 : |u - (k : ℝ) * h| ≤ δ0 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
          have := hu.2
          have e : ((k : ℝ) + 1) * h = k * h + h := by ring
          rw [e] at this
          linarith only [this, hhδ0]
        have m4 : ‖chainX h N bb σ u.toNNReal w - chainZ h N bb σ k w‖ ≤ δ0 := hcl.1.trans hsqrt
        exact hδ0' u ((k : ℝ) * h) _ _ m1 m2 m3 m4)
    have hri' : |(∫ u in (s : ℝ)..(t : ℝ), genG a bb f u.toNNReal (chainX h N bb σ u.toNNReal w)) -
        ∑ k ∈ Finset.Ico m n, h * genG a bb f (gridT h k) (chainZ h N bb σ k w)| ≤
        2 * CG * h + (t + 1) * η' := by
      refine hri.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right hnmh hη'.le
    have e : MP w - D w = (f (chainX h N bb σ t w) - f (chainZ h N bb σ n w)) -
        (f (chainX h N bb σ s w) - f (chainZ h N bb σ m w)) -
        ((∫ u in (s : ℝ)..(t : ℝ), genG a bb f u.toNNReal (chainX h N bb σ u.toNNReal w)) -
        ∑ k ∈ Finset.Ico m n, h * genG a bb f (gridT h k) (chainZ h N bb σ k w)) := by
      simp only [hMP, hD]; ring
    rw [e]
    calc _ ≤ |f (chainX h N bb σ t w) - f (chainZ h N bb σ n w)| +
          |f (chainX h N bb σ s w) - f (chainZ h N bb σ m w)| +
          |(∫ u in (s : ℝ)..(t : ℝ), genG a bb f u.toNNReal (chainX h N bb σ u.toNNReal w)) -
          ∑ k ∈ Finset.Ico m n, h * genG a bb f (gridT h k) (chainZ h N bb σ k w)| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ Lf * (Real.sqrt h * c1) + Lf * (Real.sqrt h * c1) + (2 * CG * h + (t + 1) * η') :=
          add_le_add (add_le_add hft hfs) hri'
      _ = _ := by ring
  -- integrability
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hfb : ∀ x, |f x| ≤ Cf := fun x => by rw [← Real.norm_eq_abs]; exact hCf x
  have hZm := measurable_chainZ h N bb σ hbm hσm
  have hMPint : Integrable (fun w => MP w * H w) (μ.prod (unifS d N)) :=
    integrable_mp_integrand _ (chainX h N bb σ) hXm (fun u x => genG a bb f u.toNNReal x)
      hGfc.measurable CG (fun u x => hCG a bb ha hb _ _) f hf.continuous Cf hfb H hHm CH hHb s t hst
  have hGk : ∀ k : ℕ, Measurable fun w => genG a bb f (gridT h k) (chainZ h N bb σ k w) := by
    intro k
    have hc : Continuous fun x => genG a bb f (gridT h k) x :=
      ((continuous_genG hf hac hbc (f := f)).comp (Continuous.prodMk_right (gridT h k))).congr
        fun _ => rfl
    exact hc.measurable.comp (hZm k)
  have hDm : Measurable D :=
    ((hf.continuous.measurable.comp (hZm n)).sub (hf.continuous.measurable.comp (hZm m))).sub
      (Finset.measurable_sum _ fun k _ => measurable_const.mul (hGk k))
  have hDb : ∀ w, |D w| ≤ Cf + Cf + ((n - m : ℕ) : ℝ) * (h * CG) := by
    intro w
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Ico m n, |h * genG a bb f (gridT h k) (chainZ h N bb σ k w)|
        ≤ ∑ k ∈ Finset.Ico m n, h * CG := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_pos hh0]
          exact mul_le_mul_of_nonneg_left (hCG a bb ha hb _ _) hh0.le
      _ = ((n - m : ℕ) : ℝ) * (h * CG) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hDint : Integrable (fun w => D w * H w) (μ.prod (unifS d N)) :=
    Integrable.of_bound (hDm.mul hHm).aestronglyMeasurable ((Cf + Cf + ((n - m : ℕ) : ℝ) * (h * CG)) * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hDb w) (hHb w) (abs_nonneg _) (le_trans (abs_nonneg _) (hDb w)))
  have hsplit : ∫ w, MP w * H w ∂(μ.prod (unifS d N)) =
      ∫ w, D w * H w ∂(μ.prod (unifS d N)) + ∫ w, (MP w - D w) * H w ∂(μ.prod (unifS d N)) := by
    have hdiff : Integrable (fun w => (MP w - D w) * H w) (μ.prod (unifS d N)) := by
      refine (hMPint.sub hDint).congr (ae_of_all _ fun w => ?_)
      simp only [Pi.sub_apply]; ring
    rw [← integral_add hDint hdiff]
    congr 1; funext w; ring
  have hrest : |∫ w, (MP w - D w) * H w ∂(μ.prod (unifS d N))| ≤
      (2 * (Lf : ℝ) * (Real.sqrt h * c1) + 2 * CG * h + (t + 1) * η') * CH := by
    refine abs_integral_le_of_abs_le fun w => ?_
    rw [abs_mul]
    exact mul_le_mul (hpt w) (hHb w) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hpt w))
  show |∫ w, MP w * H w ∂(μ.prod (unifS d N))| ≤ _
  rw [hsplit]
  have hsq0 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hA : ((n - m : ℕ) : ℝ) * (C * (h * Real.sqrt h)) * CH ≤ ((t : ℝ) + 1) * C * Real.sqrt h * CH := by
    have : ((n - m : ℕ) : ℝ) * (C * (h * Real.sqrt h)) = (((n - m : ℕ) : ℝ) * h) * (C * Real.sqrt h) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hnmh (mul_nonneg hC0 hsq0)
    nlinarith
  have hB : 2 * CG * h ≤ 2 * CG * Real.sqrt h := mul_le_mul_of_nonneg_left hhsq (by positivity)
  calc _ ≤ |∫ w, D w * H w ∂(μ.prod (unifS d N))| + |∫ w, (MP w - D w) * H w ∂(μ.prod (unifS d N))| :=
        abs_add_le _ _
    _ ≤ ((n - m : ℕ) : ℝ) * (C * (h * Real.sqrt h)) * CH +
        (2 * (Lf : ℝ) * (Real.sqrt h * c1) + 2 * CG * h + (t + 1) * η') * CH := add_le_add hdisc hrest
    _ ≤ ((t : ℝ) + 1) * C * Real.sqrt h * CH +
        (2 * (Lf : ℝ) * (Real.sqrt h * c1) + 2 * CG * Real.sqrt h + (t + 1) * η') * CH := by
        refine add_le_add hA (mul_le_mul_of_nonneg_right ?_ hCH0)
        linarith
    _ = _ := by ring

/-- along `h = 1/(n+1)`, `N = (n+1)^2`, the martingale-problem functional of the chain tends to `0` -/
lemma chain_mp_tendsto {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {M : ℝ} (hM : 0 ≤ M)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hσσ : ∀ z u, σ z (σ z u) = a z u) (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫)
    (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M) (hac : Continuous a) (hbc : Continuous bb)
    (hσm : ∀ t, Measurable fun x => σ (t, x))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0) (hr : ∀ i, r i ≤ s)
    (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ w, (f (chainX (1 / ((n : ℝ) + 1)) ((n + 1) ^ 2) bb σ t w) -
        f (chainX (1 / ((n : ℝ) + 1)) ((n + 1) ^ 2) bb σ s w) -
          ∫ u in (s : ℝ)..(t : ℝ), genG a bb f u.toNNReal
            (chainX (1 / ((n : ℝ) + 1)) ((n + 1) ^ 2) bb σ u.toNNReal w)) *
          ∏ i, hh i (chainX (1 / ((n : ℝ) + 1)) ((n + 1) ^ 2) bb σ (r i) w)
          ∂(μ.prod (unifS d ((n + 1) ^ 2)))) atTop (𝓝 0) := by
  obtain ⟨C', hC'0, hC'⟩ := chain_mp_cont_bound hf hfc hM a bb σ hσσ hσs ha hb hac hbc hσm
    s t hst k r hr hh
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hT0 : (0 : ℝ) ≤ t := t.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η' : ℝ := ε / (2 * (CH * ((t : ℝ) + 1) + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := hC' η' hη'0
  set q : ℝ := min δ ((ε / (2 * (C' + 1))) ^ 2) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (t : ℝ) (1 / q))
  refine ⟨N0, fun n hn => ?_⟩
  have hnR : (N0 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := 1 / ((n : ℝ) + 1) with hhdef
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [hhdef, div_le_one hn1]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hhq : h ≤ q := by
    rw [hhdef, div_le_iff₀ hn1]
    have : 1 / q < n + 1 := by linarith [le_max_right (t : ℝ) (1 / q)]
    rw [div_lt_iff₀ hq0] at this
    linarith
  have hhδ : h ≤ δ := hhq.trans (min_le_left _ _)
  have hN : (t : ℝ) + 1 ≤ (((n + 1) ^ 2 : ℕ) : ℝ) * h := by
    rw [hhdef]; push_cast
    rw [show ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) = n + 1 by field_simp]
    linarith [le_max_left (t : ℝ) (1 / q)]
  have hb := hδ' h hh0 hh1 hhδ ((n + 1) ^ 2) hN μ
  rw [Real.dist_eq, sub_zero]
  have hsq : Real.sqrt h ≤ ε / (2 * (C' + 1)) := by
    calc Real.sqrt h ≤ Real.sqrt ((ε / (2 * (C' + 1))) ^ 2) := Real.sqrt_le_sqrt (hhq.trans (min_le_right _ _))
      _ = ε / (2 * (C' + 1)) := Real.sqrt_sq (by positivity)
  have h1 : C' * Real.sqrt h < ε / 2 := by
    calc C' * Real.sqrt h ≤ C' * (ε / (2 * (C' + 1))) := mul_le_mul_of_nonneg_left hsq hC'0
      _ < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have h2 : CH * ((t : ℝ) + 1) * η' < ε / 2 := by
    rw [hη', mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hCH0 (by linarith : (0:ℝ) ≤ (t : ℝ) + 1)]
  linarith

end EthierKurtz.EX

-- ===== EXSqrt =====

open MeasureTheory Filter Topology Matrix
open scoped NNReal RealInnerProductSpace MatrixOrder

namespace EthierKurtz.EX

variable {d : ℕ}

lemma continuous_of_matrixEntries {X : Type*} [TopologicalSpace X]
    {F : X → Matrix (Fin d) (Fin d) ℝ}
    (hF : Continuous fun x => FunctionalInequalities.Analysis.matrixEntries (F x)) : Continuous F := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have := (PiLp.continuous_apply 2 (fun _ : Fin d × Fin d => ℝ) (i, j)).comp hF
  exact this

lemma exists_sqrt_coeff {X : Type*} [PseudoMetricSpace X] (c : ℝ) (hc : 0 < c)
    (a : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ha : LocallyLipschitz a)
    (hsym : ∀ z u v, ⟪a z u, v⟫ = ⟪u, a z v⟫)
    (hell : ∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ ⟪θ, a z θ⟫) :
    ∃ σ : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), Continuous σ ∧
      (∀ z u, σ z (σ z u) = a z u) ∧ (∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) := by
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  let Ma : X → Matrix (Fin d) (Fin d) ℝ := fun z => T.symm (a z)
  have hTa : ∀ z, T (Ma z) = a z := fun z => T.apply_symm_apply _
  have hadj : ∀ z, star (a z) = a z := fun z => by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ((ContinuousLinearMap.eq_adjoint_iff (a z) (a z)).mpr (hsym z)).symm
  have hHerm : ∀ z, (Ma z).IsHermitian := fun z => by
    show star (Ma z) = Ma z
    have : T (star (Ma z)) = T (Ma z) := by rw [map_star, hTa, hadj]
    exact T.injective this
  have hPD : ∀ z, (Ma z).PosDef := fun z => by
    refine PosDef.of_dotProduct_mulVec_pos (hHerm z) fun x hx => ?_
    have h1 := inner_toEuclideanCLM (Ma z) (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    rw [hTa] at h1
    have h2 := hell z (WithLp.toLp 2 x)
    have h3 : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      intro h; apply hx; simpa using congrArg WithLp.ofLp h
    have h4 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr h3
    rw [star_trivial]
    have : 0 < c * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by positivity
    simp only at h1
    linarith
  have hLipM : LocallyLipschitz fun z => FunctionalInequalities.Analysis.matrixEntries (Ma z) := by
    have hL := (FunctionalInequalities.Analysis.operatorMatrixL
      (EuclideanSpace.basisFun (Fin d) ℝ)).lipschitz.locallyLipschitz.comp ha
    exact hL
  have hMc : Continuous Ma := continuous_of_matrixEntries hLipM.continuous
  have hS := FunctionalInequalities.Analysis.locallyLipschitz_matrixEntries_sqrt_readable Ma hMc hPD hLipM
  have hSc : Continuous fun z => CFC.sqrt (Ma z) := continuous_of_matrixEntries hS.continuous
  refine ⟨fun z => T (CFC.sqrt (Ma z)), ?_, ?_, ?_⟩
  · have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T.toAlgEquiv.toLinearMap
    exact hT.comp hSc
  · intro z u
    have h0 : 0 ≤ Ma z := (hPD z).posSemidef.nonneg
    show (T (CFC.sqrt (Ma z)) * T (CFC.sqrt (Ma z))) u = a z u
    rw [← map_mul, CFC.sqrt_mul_sqrt_self (Ma z) h0, hTa]
  · intro z u w
    have hsa : star (T (CFC.sqrt (Ma z))) = T (CFC.sqrt (Ma z)) := by
      rw [← map_star, (CFC.sqrt_nonneg (Ma z)).isSelfAdjoint.star_eq]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hsa]

end EthierKurtz.EX

-- ===== EXSmooth =====

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

lemma chainX_sub_eq (h : ℝ) (N : ℕ)
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (s t : ℝ≥0) (w) : chainX h N bb σ t w - chainX h N bb σ s w =
      ∑ k ∈ Finset.range N, (rho h k t - rho h k s) •
        (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w) := by
  unfold chainX
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_smul]

lemma chainX_sub_bound {h : ℝ} {N : ℕ}
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (s t : ℝ≥0) (w) :
    ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ≤ N * (Real.sqrt h * (M + Real.sqrt (M * d))) := by
  rw [chainX_sub_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range N, ‖(rho h k t - rho h k s) •
        (chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w)‖
      ≤ ∑ k ∈ Finset.range N, Real.sqrt h * (M + Real.sqrt (M * d)) :=
        Finset.sum_le_sum fun k _ => by
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : |rho h k t - rho h k s| ≤ 1 := by
            rw [abs_sub_le_iff]
            constructor <;> linarith [rho_nonneg h k t, rho_le_one h k t, rho_nonneg h k s,
              rho_le_one h k s]
          have h2 := chainZ_incr_le (N := N) hσσ hσs ha hb hh0 hh1 k w
          calc |rho h k t - rho h k s| * ‖chainZ h N bb σ (k + 1) w - chainZ h N bb σ k w‖
              ≤ 1 * (Real.sqrt h * (M + Real.sqrt (M * d))) :=
                mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- the fourth-moment bound for the interpolated chain, in `lintegral` form -/
lemma chainX_moment4_lintegral {h : ℝ} {N : ℕ}
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hσσ : ∀ z u, σ z (σ z u) = a z u)
    (hσs : ∀ z u w, ⟪σ z u, w⟫ = ⟪u, σ z w⟫) (ha : ∀ z, ‖a z‖ ≤ M) (hb : ∀ z, ‖bb z‖ ≤ M)
    (hbm : ∀ t, Measurable fun x => bb (t, x)) (hσm : ∀ t, Measurable fun x => σ (t, x))
    (hh0 : 0 < h) (hh1 : h ≤ 1) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (s t : ℝ≥0) (hst : dist s t ≤ 1) :
    ∫⁻ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ₑ ^ 4 ∂(μ.prod (unifS d N)) ≤
      ENNReal.ofReal (27 * (2 * (M + Real.sqrt (M * d)) ^ 4 + 8 * M ^ 4 + 24 * (M * d) ^ 2) *
        dist s t ^ 2) := by
  have hXm := measurable_chainX h N bb σ hbm hσm
  have hXt : ∀ τ, Measurable (chainX h N bb σ τ) := fun τ =>
    hXm.comp (measurable_const.prodMk measurable_id)
  -- reduce to `s ≤ t`
  have key : ∀ s t : ℝ≥0, s ≤ t → (t : ℝ) - s ≤ 1 →
      ∫⁻ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ₑ ^ 4 ∂(μ.prod (unifS d N)) ≤
      ENNReal.ofReal (27 * (2 * (M + Real.sqrt (M * d)) ^ 4 + 8 * M ^ 4 + 24 * (M * d) ^ 2) *
        ((t : ℝ) - s) ^ 2) := by
    intro s t hst ht1
    have hint : Integrable (fun w => ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ^ 4)
        (μ.prod (unifS d N)) := by
      refine Integrable.of_bound (((hXt t).sub (hXt s)).norm.pow_const 4).aestronglyMeasurable
        ((N * (Real.sqrt h * (M + Real.sqrt (M * d)))) ^ 4) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (chainX_sub_bound hσσ hσs ha hb hh0 hh1 s t w) 4
    have e : ∫⁻ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ₑ ^ 4 ∂(μ.prod (unifS d N)) =
        ENNReal.ofReal (∫ w, ‖chainX h N bb σ t w - chainX h N bb σ s w‖ ^ 4 ∂(μ.prod (unifS d N))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => by positivity)]
      refine lintegral_congr fun w => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    rw [e]
    exact ENNReal.ofReal_le_ofReal (chainX_moment4 hσσ hσs ha hb hbm hσm hh0 hh1 μ s t hst ht1)
  rcases le_total s t with h' | h'
  · have hd : dist s t = (t : ℝ) - s := by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]
    rw [hd] at hst ⊢
    exact key s t h' hst
  · have hd : dist s t = (s : ℝ) - t := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]
    rw [hd] at hst ⊢
    have := key t s h' hst
    refine le_trans (le_of_eq ?_) this
    refine lintegral_congr fun w => ?_
    rw [← enorm_neg, neg_sub]

lemma map_eq_of_fdd {Ωs : ℕ → Type} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d)) (hX0 : ∀ n, Measurable (X n 0))
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY0 : Measurable (Y 0))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ) (φ : ℕ → ℕ)
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q))) :
    Measure.map (Y 0) Q = μ := by
  haveI : IsProbabilityMeasure (Measure.map (Y 0) Q) := Measure.isProbabilityMeasure_map hY0.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  let F : (Fin 1 → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    g.compContinuous ⟨fun x => x 0, continuous_apply 0⟩
  have h1 := hfdd 1 (fun _ => 0) F
  have e1 : ∀ n, ∫ w, F (fun i => X (φ n) ((fun _ => (0 : ℝ≥0)) i) w) ∂P (φ n) = ∫ x, g x ∂μ := by
    intro n
    rw [← h0 (φ n), integral_map (hX0 (φ n)).aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  have e2 : ∫ w, F (fun i => Y ((fun _ => (0 : ℝ≥0)) i) w) ∂Q = ∫ x, g x ∂(Measure.map (Y 0) Q) := by
    rw [integral_map hY0.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  simp_rw [e1] at h1
  rw [e2] at h1
  exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

/-- Stage 1: existence for locally Lipschitz, uniformly elliptic `a` and continuous `b`,
with a uniform fourth-moment modulus. -/
theorem smooth_exists_main (d : ℕ) (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      LocallyLipschitz a → Continuous b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion a b μ P X ∧
            ∀ s t : ℝ≥0, dist s t ≤ 1 →
              ∫⁻ w, ‖X t w - X s w‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * dist s t ^ 2) := by
  set K0 : ℝ := 27 * (2 * (M + Real.sqrt (M * d)) ^ 4 + 8 * M ^ 4 + 24 * (M * d) ^ 2) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨9 * K0, by positivity, ?_⟩
  intro a b ha hb hsym hell hbd μ hμ
  have haM : ∀ z, ‖a z‖ ≤ M := fun z => (hbd z).1
  have hbM : ∀ z, ‖b z‖ ≤ M := fun z => (hbd z).2
  obtain ⟨σ, hσc, hσσ, hσs⟩ := exists_sqrt_coeff c hc a ha hsym hell
  have hac : Continuous a := ha.continuous
  have hσm : ∀ t, Measurable fun x => σ (t, x) := fun t =>
    (hσc.comp (Continuous.prodMk_right t)).measurable
  have hbm : ∀ t, Measurable fun x => b (t, x) := fun t =>
    (hb.comp (Continuous.prodMk_right t)).measurable
  let Ωs : ℕ → Type := fun n => EuclideanSpace ℝ (Fin d) × (Fin ((n + 1) ^ 2) → Fin d → Bool)
  let P : ∀ n, Measure (Ωs n) := fun n => μ.prod (unifS d ((n + 1) ^ 2))
  haveI hP : ∀ n, IsProbabilityMeasure (P n) := fun n => by
    simp only [P]; infer_instance
  let X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d) := fun n =>
    chainX (1 / ((n : ℝ) + 1)) ((n + 1) ^ 2) b σ
  have hhn0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hhn1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2) := fun n =>
    measurable_chainX _ _ b σ hbm hσm
  have hX0eq : ∀ n (w : Ωs n), X n 0 w = w.1 := fun n w => by
    have := chainX_grid (1 / ((n : ℝ) + 1)) ((n + 1) ^ 2) b σ (hhn0 n) 0 w
    have hg : gridT (1 / ((n : ℝ) + 1)) 0 = 0 := by simp [gridT]
    rw [hg] at this
    exact this
  have h0 : ∀ n, Measure.map (X n 0) (P n) = μ := fun n => by
    have : X n 0 = Prod.fst := funext (hX0eq n)
    rw [this]
    show Measure.map Prod.fst (μ.prod (unifS d ((n + 1) ^ 2))) = μ
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hK : ∀ n (s t : ℝ≥0), dist s t ≤ 1 →
      ∫⁻ w, ‖X n t w - X n s w‖ₑ ^ 4 ∂P n ≤ ENNReal.ofReal (K0 * dist s t ^ 2) := fun n s t hst =>
    chainX_moment4_lintegral hσσ hσs haM hbM hbm hσm (hhn0 n) (hhn1 n) μ s t hst
  obtain ⟨φ, hφ, Ω', m', Q, hQ, Y, hYm, hYc, hYmom, hfdd⟩ :=
    EthierKurtz.ex_compactness Ωs P X hXm μ h0 K0 hK00 hK
  letI : MeasurableSpace Ω' := m'
  refine ⟨Ω', m', Q, hQ, Y, hYc, ⟨hYm, ?_, ?_⟩, ?_⟩
  · exact map_eq_of_fdd P X (fun n => (hXm n).comp (measurable_const.prodMk measurable_id)) Q Y
      (hYm.comp (measurable_const.prodMk measurable_id)) μ h0 φ hfdd
  · intro f hf hfc s t hst k r hr hh
    obtain ⟨CG, hCG0, hCG⟩ := genG_bound hf hfc hM
    obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
    have hfb : ∀ x, |f x| ≤ Cf := fun x => by rw [← Real.norm_eq_abs]; exact hCf x
    have hGc := continuous_genG_real hf hac hb (f := f)
    have h1 := tendsto_mp_functional (fun n => P (φ n)) (fun n => X (φ n)) (fun n => hXm (φ n)) Q Y hYm
      hfdd (fun u x => genG a b f u.toNNReal x) hGc.measurable
      (fun u => (hGc.comp (Continuous.prodMk_right u)).congr fun _ => rfl) CG
      (fun u x => hCG a b haM hbM _ _) f hf.continuous Cf hfb s t hst k r hh
    have h2 := (chain_mp_tendsto hf hfc hM a b σ hσσ hσs haM hbM hac hb hσm μ s t hst k r hr hh).comp
      hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  · intro s t hst
    refine (hYmom s t).trans (ENNReal.ofReal_le_ofReal ?_)
    have hd0 : 0 ≤ dist s t := dist_nonneg
    have : (dist s t + 2) ^ 2 ≤ 9 := by nlinarith
    calc K0 * (dist s t + 2) ^ 2 * dist s t ^ 2 ≤ K0 * 9 * dist s t ^ 2 := by
          gcongr
      _ = 9 * K0 * dist s t ^ 2 := by ring

end EthierKurtz.EX

-- ===== main =====
open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal
theorem solution (d : ℕ) (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      LocallyLipschitz a → Continuous b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X ∧
            ∀ s t : ℝ≥0, dist s t ≤ 1 →
              ∫⁻ w, ‖X t w - X s w‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * dist s t ^ 2) :=
  EthierKurtz.EX.smooth_exists_main d c M hc hM
