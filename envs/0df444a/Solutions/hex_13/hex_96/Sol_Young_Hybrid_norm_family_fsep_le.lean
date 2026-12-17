-- Prove2me | solution 1 for Young.Hybrid.norm_family_fsep_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:10:13.390346+00:00
-- url     : https://prove2.me/submissions/d53f3ac7-9bdf-42eb-9111-a7fca5102163

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_9d.hex_47.Thm_Young_Hybrid_YWeight_continuous
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_2b.hex_ed.Thm_Young_Hybrid_famG_nonneg
import Theorems.hex_bf.hex_e5.Thm_Young_Hybrid_integral_famPair_block_le
import Theorems.hex_c7.hex_41.Thm_Young_Hybrid_lintegral_shifted_le
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_e0.hex_5a.Thm_Young_Hybrid_norm_family_W_le
import Theorems.hex_26.hex_81.Thm_Young_Hybrid_sum_norm_sq_mul_unimod
import Theorems.hex_d0.hex_de.Thm_Young_Hybrid_w_abs_div_eq_zero
import Mathlib

/-!
# The separated family bound with the height shift (blueprint, Prop. 5.5 Step 8)

The separation (`SInftySep`) writes the joint weight `f(u, v)` as
`∫ c(z) (u₁/u₂)^{iτ} ψ_σ(u) \bar{(v₁/v₂)^{iτ} ψ'_σ(v)} F(z) dz` with `z = σ + iη`, `τ = cη`.
The factor `(u₁/u₂)^{iτ} \bar{(v₁/v₂)^{iτ}} = e^{iτL(u,v)}` moves the weight `w(|t|/T)` to
`w(|t − τ|/T)` (`wHat_mul_exp`); the unimodular `ψ_σ, ψ'_σ` go into the coefficients. For fixed
`σ`, the `η`-average of the shifted weight is controlled by `lintegral_shifted_le`, which gives the
gain `T/c` against one `Δ`-bound at height `2s`, `s ≥ max(4T, c)` (`norm_family_fsep_le`).
-/

open Finset MeasureTheory Filter
open scoped ComplexConjugate

namespace Young.Hybrid



theorem continuous_wShift (w : YWeight) (T τ : ℝ) : Continuous (wShift w T τ) :=
  w.continuous.comp ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const T)

theorem wShift_eq_zero (w : YWeight) {T τ t : ℝ} (hT : 0 < T) (h : 2 * T ≤ |t - τ|) :
    wShift w T τ t = 0 := w_abs_div_eq_zero w hT (t := t - τ) h

theorem hasCompactSupport_wShift (w : YWeight) {T : ℝ} (hT : 0 < T) (τ : ℝ) :
    HasCompactSupport (wShift w T τ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := τ - 2 * T) (b := τ + 2 * T)) fun t ht ↦ ?_
  have h : 2 * T ≤ |t - τ| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h' | h'
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact wShift_eq_zero w hT h

/-- `ŵ_T(L) e^{iτL} = Ŵ_τ(L)` with `W_τ(t) = w(|t − τ|/T)`. -/
theorem wHat_mul_exp (w : YWeight) (T τ L : ℝ) :
    wHat w T L * Complex.exp ((τ * L : ℝ) * Complex.I) = wHatW (wShift w T τ) L := by
  unfold wHat wHatW wShift
  rw [← integral_mul_const]
  have := integral_add_right_eq_self (μ := volume)
    (fun t : ℝ ↦ (w.w (|t - τ| / T) : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I)) τ
  simp only [add_sub_cancel_right] at this
  rw [← this]
  congr 1; ext t
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem eitPair_mul_conj {N : ℝ} {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N) (τ : ℝ) :
    eitPair τ u * conj (eitPair τ v) = Complex.exp ((τ * logRatio u v : ℝ) * Complex.I) := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  unfold eitPair logRatio
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have h1 : (u.1 : ℝ) ≠ 0 := by positivity
  have h2 : (u.2 : ℝ) ≠ 0 := by positivity
  have h3 : (v.1 : ℝ) ≠ 0 := by positivity
  have h4 : (v.2 : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul h1 h4, Real.log_mul h3 h2]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring



theorem continuous_famPair (R : ℝ) (ℓ : ℕ) (N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    Continuous (famPair R ℓ N A A') :=
  ((continuous_famG _ _ _ _).add (continuous_famG _ _ _ _)).div_const 2

theorem famPair_nonneg (R : ℝ) (ℓ : ℕ) (N : ℝ) (A A' : ℕ × ℕ → ℂ) (t : ℝ) :
    0 ≤ famPair R ℓ N A A' t := by
  unfold famPair
  have := famG_nonneg (Θ := allΘ) R ℓ N A t
  have := famG_nonneg (Θ := allΘ) R ℓ N A' t
  positivity



theorem integrable_inv_one_add_sq : Integrable fun σ : ℝ ↦ ((1 + |σ|) ^ 2)⁻¹ := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine h.congr (Eventually.of_forall fun σ ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]



end Young.Hybrid



open Finset MeasureTheory Filter
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The separated family bound with the height shift.** If
`f(u, v) = ∫ c(z) ((u₁/u₂)^{iτ} ψ_σ(u)) \bar{((v₁/v₂)^{iτ} ψ'_σ(v))} F(z) dz` with `z = σ + iη`,
`τ = cη`, `|c(z)| ≤ 1`, unimodular `ψ, ψ'` and `|F(z)| ≤ μ (1+|σ|)^{-2} (1+|η|)^{-2}`, and
`Δ(R, ℓ, 2s, N) ≤ D` with `s ≥ max(4T, c)`, then the `χ`-family of bilinear forms with the weight
`ŵ_T(L) f(u, v)` is at most `K · 64 B μ I (T/c) · D (‖A‖² + ‖A'‖²)/2`, `I = ∫ (1+|σ|)^{-2}`. -/
theorem solution (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R N : ℝ) (κ : ℕ → ℂ) {K : ℝ} (hκ : ∀ c, ‖κ c‖ ≤ K)
    (A A' : ℕ × ℕ → ℂ) (F : ℂ → ℂ) (hFm : Measurable F) {μ : ℝ}
    (hFb : ∀ z : ℂ, ‖F z‖ ≤ μ * ((1 + |z.re|) ^ 2)⁻¹ * ((1 + |z.im|) ^ 2)⁻¹)
    (cw : ℂ → ℂ) (hcw : ∀ z, ‖cw z‖ ≤ 1) (ψ ψ' : ℝ → ℕ × ℕ → ℂ)
    (hψ : ∀ σ u, ‖ψ σ u‖ = 1) (hψ' : ∀ σ v, ‖ψ' σ v‖ = 1) {c : ℝ} (hc : 0 < c)
    (hint : ∀ u v, Integrable fun z : ℂ ↦ cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) * F z)
    (f : ℕ × ℕ → ℕ × ℕ → ℂ)
    (hf : ∀ u ∈ pairs N, ∀ v ∈ pairs N, f u v = ∫ z : ℂ, cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) * F z)
    {s D : ℝ} (hs4 : 4 * T ≤ s) (hsc : c ≤ s) (hY : YoungBound allΘ R ℓ (2 * s) N D) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
          f u v else 0‖ ≤
      K * (64 * B * μ * (∫ σ : ℝ, ((1 + |σ|) ^ 2)⁻¹) * (T / c) *
        (D * (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2) / 2)) := by
  have hs : 0 < s := hc.trans_le hsc
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  have hμ : 0 ≤ μ := by
    have := (norm_nonneg _).trans (hFb 0)
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, add_zero, one_pow, inv_one,
      mul_one] at this
    exact this
  have hφℓ : (0 : ℝ) < ℓ.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
  set Dp : ℝ := D * (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2) / 2 with hDp
  have hDp0 : 0 ≤ Dp := by
    have h := integral_famPair_block_le hs hY A A' 0
    refine le_trans ?_ (h.trans (le_of_eq ?_))
    · exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ famPair_nonneg _ _ _ _ _ _
    · rfl
  set Iσ : ℝ := ∫ σ : ℝ, ((1 + |σ|) ^ 2)⁻¹ with hIσ
  set Ac : ℝ → ℕ × ℕ → ℂ := fun σ p ↦ A p * ψ σ p with hAc
  set A'c : ℝ → ℕ × ℕ → ℂ := fun σ p ↦ A' p * ψ' σ p with hA'c
  set S : ℂ → ℂ := fun z ↦ ∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    if orthCond ℓ u v then twist (Ac z.re) x u * conj (twist (A'c z.re) x v) *
      wHatW (wShift w T (c * z.im)) (logRatio u v) else 0 with hS
  set g : (Σ j : ℕ, DirichletCharacter ℂ j) → ℕ × ℕ → ℕ × ℕ → ℂ → ℂ := fun x u v z ↦
    if orthCond ℓ u v then κ x.1 * (twist A x u * conj (twist A' x v) *
      wHat w T (logRatio u v)) * (cw z * ((eitPair (c * z.im) u * ψ z.re u) *
        conj (eitPair (c * z.im) v * ψ' z.re v)) * F z) else 0 with hg
  have hgint : ∀ x u v, Integrable (g x u v) := fun x u v ↦ by
    simp only [hg]
    split_ifs
    · exact (hint u v).const_mul _
    · exact integrable_zero _ _ _
  have hpt : ∀ z, cw z * F z * S z =
      ∑ x ∈ primFam R ℓ, ∑ u ∈ pairs N, ∑ v ∈ pairs N, g x u v z := fun z ↦ by
    simp only [hS, hg, mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
    split_ifs
    · rw [← wHat_mul_exp, ← eitPair_mul_conj hu hv]
      simp only [hAc, hA'c, twist, map_mul]; ring
    · simp
  have key : ∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
      (if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
        f u v else 0) = ∫ z, cw z * F z * S z := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun u _ ↦
      integrable_finsetSum _ fun v _ ↦ hgint x u v]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hgint x u v, mul_sum]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [integral_finsetSum _ fun v _ ↦ hgint x u v, mul_sum]
    refine sum_congr rfl fun v hv ↦ ?_
    simp only [hg]
    split_ifs
    · rw [integral_const_mul, hf u hu v hv]; ring
    · simp
  -- pointwise: `φ(ℓ) |c F S| ≤ |F| K ∫ W_τ G_σ`
  set I : ℂ → ℝ := fun z ↦ ∫ t, wShift w T (c * z.im) t *
    famPair R ℓ N (Ac z.re) (A'c z.re) t with hI
  have hSle : ∀ z, (ℓ.totient : ℝ) * ‖cw z * F z * S z‖ ≤ ‖F z‖ * (K * I z) := fun z ↦ by
    have h := norm_family_W_le (continuous_wShift w T (c * z.im))
      (hasCompactSupport_wShift w hT (c * z.im)) (fun t ↦ w.nonneg _) hℓ R N κ hκ
      (Ac z.re) (A'c z.re)
    rw [norm_mul, norm_mul]
    have h1 := hcw z
    calc (ℓ.totient : ℝ) * (‖cw z‖ * ‖F z‖ * ‖S z‖)
        = ‖cw z‖ * ‖F z‖ * ((ℓ.totient : ℝ) * ‖S z‖) := by ring
      _ ≤ 1 * ‖F z‖ * (K * I z) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h (by positivity)
            (by positivity)
      _ = _ := by ring
  rw [key]
  have hstep1 : (ℓ.totient : ℝ) * ‖∫ z, cw z * F z * S z‖ ≤
      (∫⁻ z, ENNReal.ofReal ((ℓ.totient : ℝ) * ‖cw z * F z * S z‖)).toReal := by
    have h := norm_integral_le_lintegral_norm (μ := volume) fun z ↦ cw z * F z * S z
    have e : ∫⁻ z, ENNReal.ofReal ((ℓ.totient : ℝ) * ‖cw z * F z * S z‖) =
        ENNReal.ofReal (ℓ.totient : ℝ) * ∫⁻ z, ENNReal.ofReal ‖cw z * F z * S z‖ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext z
      rw [ENNReal.ofReal_mul hφℓ.le]
    rw [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal hφℓ.le]
    exact mul_le_mul_of_nonneg_left h hφℓ.le
  refine hstep1.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hSle z)).trans ?_
  -- to the iterated `σ, η` integral
  have hemb := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hemb.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  refine (lintegral_prod_le _).trans ?_
  -- for each `σ`, the `η`-average
  have hσ : ∀ σ : ℝ, ∫⁻ η : ℝ, ENNReal.ofReal (‖F (Complex.measurableEquivRealProd.symm (σ, η))‖ *
      (K * I (Complex.measurableEquivRealProd.symm (σ, η)))) ≤
      ENNReal.ofReal (K * (64 * B * μ * (T / c) * Dp) * ((1 + |σ|) ^ 2)⁻¹) := by
    intro σ
    set m : ℝ → ℝ := fun η ↦ ‖F (Complex.measurableEquivRealProd.symm (σ, η))‖ with hm
    have hmm : Measurable m := (hFm.comp (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_const.prodMk measurable_id))).norm
    have hmμ : ∀ η, m η ≤ (μ * ((1 + |σ|) ^ 2)⁻¹) * ((1 + |η|) ^ 2)⁻¹ := fun η ↦ by
      have := hFb (Complex.measurableEquivRealProd.symm (σ, η))
      simpa [hm, Complex.measurableEquivRealProd_symm_apply] using this
    have hblock : ∀ a, ∫ t in a..a + s, famPair R ℓ N (Ac σ) (A'c σ) t ≤ Dp := fun a ↦ by
      have h := integral_famPair_block_le hs hY (Ac σ) (A'c σ) a
      rwa [sum_norm_sq_mul_unimod N A (ψ σ) (hψ σ),
        sum_norm_sq_mul_unimod N A' (ψ' σ) (hψ' σ)] at h
    have hmain := lintegral_shifted_le (continuous_famPair R ℓ N (Ac σ) (A'c σ))
      (famPair_nonneg R ℓ N (Ac σ) (A'c σ)) hblock (W := fun t ↦ w.w (|t| / T))
      (w.continuous.comp (continuous_abs.div_const T)) (fun t ↦ w.nonneg _) hT
      (fun t ↦ hB _) (fun t ht ↦ w_abs_div_eq_zero w hT ht) hmm (fun η ↦ norm_nonneg _) hmμ hc
      hs4 hsc
    have e : ∀ η : ℝ, ENNReal.ofReal (‖F (Complex.measurableEquivRealProd.symm (σ, η))‖ *
        (K * I (Complex.measurableEquivRealProd.symm (σ, η)))) =
        ENNReal.ofReal K * ENNReal.ofReal (m η *
          ∫ t, w.w (|t - c * η| / T) * famPair R ℓ N (Ac σ) (A'c σ) t) := fun η ↦ by
      rw [← ENNReal.ofReal_mul hK]
      congr 1
      simp only [hm, hI, wShift, Complex.measurableEquivRealProd_symm_apply]
      ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hmain).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hK]
    congr 1; ring
  refine (lintegral_mono hσ).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (Young.Hybrid.integrable_inv_one_add_sq.const_mul _)
    (Eventually.of_forall fun σ ↦ by positivity), integral_const_mul]
  congr 1
  rw [hDp, hIσ]; ring
