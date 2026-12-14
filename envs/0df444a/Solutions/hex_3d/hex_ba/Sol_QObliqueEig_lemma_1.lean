-- Prove2me | solution 1 for QObliqueEig.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:19:36.124663+00:00
-- url     : https://prove2.me/submissions/c73963a1-5fd2-46f5-a21c-8a6e0b55d4ed

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

open QObliqueEig

namespace P2M_3dba95e1

open MeasureTheory Set
open scoped Interval

/-- `γ'` times a function continuous on `[0,1]` is interval integrable. -/
lemma intble {γ : ℝ → ℂ} (hγ : IsLoop γ) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) :
    IntervalIntegrable (fun t => deriv γ t * c t) volume 0 1 := by
  obtain ⟨⟨K, hK⟩, -⟩ := hγ
  have hbound : ∀ t ∈ Ioo (0:ℝ) 1, ‖deriv γ t‖ ≤ K := fun t ht =>
    norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hK
  have hint : IntervalIntegrable (deriv γ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact Measure.integrableOn_of_bounded (by simp) (measurable_deriv γ).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hbound))
  exact hint.mul_continuousOn (by rwa [uIcc_of_le zero_le_one])

lemma ac_re {f : ℝ → ℂ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Complex.reCLM (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hsum => lt_of_le_of_lt ?_ (h E hE hsum)⟩
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.reCLM_apply, Complex.reCLM_apply, Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

lemma ac_im {f : ℝ → ℂ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Complex.imCLM (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hsum => lt_of_le_of_lt ?_ (h E hE hsum)⟩
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.imCLM_apply, Complex.imCLM_apply, Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

lemma ftc_clm {g G : ℝ → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hL : AbsolutelyContinuousOnInterval (fun t => L (g t)) 0 1)
    (hG : IntervalIntegrable G volume 0 1)
    (hae : ∀ᵐ t ∂volume, t ∈ Ι (0:ℝ) 1 → HasDerivAt g (G t) t) :
    L (∫ t in (0:ℝ)..1, G t) = L (g 1) - L (g 0) := by
  rw [← L.intervalIntegral_comp_comm hG, ← hL.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hae] with t ht htI
  exact ((L.hasFDerivAt.comp_hasDerivAt t (ht htI)).deriv).symm

lemma hasDerivAt_phi (μ z : ℂ) (hz : z ≠ μ) (m : ℕ) :
    HasDerivAt (fun w : ℂ => ((w - μ)⁻¹) ^ (m+1))
      (-((m:ℂ)+1) * ((z - μ) ^ (m+1+1))⁻¹) z := by
  have hz' : z - μ ≠ 0 := sub_ne_zero.2 hz
  have h0 : HasDerivAt (fun w : ℂ => w - μ) 1 z := (hasDerivAt_id z).sub_const μ
  have h1 : HasDerivAt (fun w : ℂ => (w - μ)⁻¹) (-1 / (z - μ) ^ 2) z := h0.fun_inv hz'
  have h2 := h1.fun_pow (m+1)
  refine h2.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, inv_pow]
  field_simp
  ring

lemma integral_vanish {γ : ℝ → ℂ} (hγ : IsLoop γ) {μ : ℂ} (hne : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ μ)
    (m : ℕ) : ∫ t in (0:ℝ)..1, deriv γ t * ((γ t - μ) ^ (m+1+1))⁻¹ = 0 := by
  have hγ' := hγ
  obtain ⟨⟨K, hK⟩, hγ01⟩ := hγ
  have hγc : ContinuousOn γ (Icc 0 1) := hK.continuousOn
  have hcont : ContinuousOn (fun t => ((γ t - μ) ^ (m+1+1))⁻¹) (Icc 0 1) :=
    ((hγc.sub continuousOn_const).pow _).inv₀ fun t ht => pow_ne_zero _ (sub_ne_zero.2 (hne t ht))
  have hF := intble hγ' hcont
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ t ∈ Icc (0:ℝ) 1, δ ≤ ‖γ t - μ‖ := by
    obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      ((hγc.sub continuousOn_const).norm)
    exact ⟨‖γ t0 - μ‖, norm_pos_iff.2 (sub_ne_zero.2 (hne t0 ht0)), fun t ht => hmin ht⟩
  set h : ℝ → ℂ := fun t => (γ t - μ)⁻¹ with hh
  have hLip : LipschitzOnWith (Real.toNNReal (K / δ ^ 2)) h (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hs0 : γ s - μ ≠ 0 := sub_ne_zero.2 (hne s hs)
    have ht0 : γ t - μ ≠ 0 := sub_ne_zero.2 (hne t ht)
    have hK' : dist (γ s) (γ t) ≤ K * dist s t := hK.dist_le_mul s hs t ht
    have h1 := hδ s hs
    have h2 := hδ t ht
    have hprod : δ ^ 2 ≤ ‖γ s - μ‖ * ‖γ t - μ‖ := by
      rw [sq]; exact mul_le_mul h1 h2 hδpos.le (le_trans hδpos.le h1)
    simp only [hh]
    rw [dist_eq_norm, inv_sub_inv hs0 ht0, norm_div, norm_mul, sub_sub_sub_cancel_right,
      ← dist_eq_norm, dist_comm, div_le_iff₀ (by positivity)]
    calc dist (γ s) (γ t) ≤ K * dist s t := hK'
      _ = K / δ ^ 2 * dist s t * δ ^ 2 := by field_simp
      _ ≤ K / δ ^ 2 * dist s t * (‖γ s - μ‖ * ‖γ t - μ‖) := by gcongr
  have hAC1 : AbsolutelyContinuousOnInterval h 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le zero_le_one]; exact hLip
  have hACpow : ∀ n : ℕ, AbsolutelyContinuousOnInterval (fun t => h t ^ n) 0 1 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      exact (LipschitzWith.const (1:ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval
    | succ n ih =>
      have := hAC1.fun_smul ih
      have e : (fun t => h t ^ (n+1)) = (fun t => h t • h t ^ n) := by
        funext t; rw [smul_eq_mul, pow_succ']
      rw [e]; exact this
  set G : ℝ → ℂ := fun t => -((m:ℂ)+1) * (deriv γ t * ((γ t - μ) ^ (m+1+1))⁻¹) with hG
  have hGint : IntervalIntegrable G volume 0 1 := hF.const_mul _
  have hae : ∀ᵐ t ∂volume, t ∈ Ι (0:ℝ) 1 → HasDerivAt (fun t => h t ^ (m+1)) (G t) t := by
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hK.ae_differentiableWithinAt_of_mem, h1] with t ht ht1 htI
    rw [uIoc_of_le zero_le_one] at htI
    have htIoo : t ∈ Ioo (0:ℝ) 1 := ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩
    have htIcc : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self htIoo
    have hd : DifferentiableAt ℝ γ t :=
      (ht htIcc).differentiableAt (Icc_mem_nhds htIoo.1 htIoo.2)
    exact ((hasDerivAt_phi μ (γ t) (hne t htIcc) m).comp t hd.hasDerivAt).congr_deriv
      (by simp only [hG]; ring)
  have hgAC := hACpow (m+1)
  have hre := ftc_clm Complex.reCLM (ac_re hgAC) hGint hae
  have him := ftc_clm Complex.imCLM (ac_im hgAC) hGint hae
  have hGzero : ∫ t in (0:ℝ)..1, G t = 0 := by
    apply Complex.ext
    · simpa [hh, hγ01] using hre
    · simpa [hh, hγ01] using him
  have hGeq : ∫ t in (0:ℝ)..1, G t =
      -((m:ℂ)+1) * ∫ t in (0:ℝ)..1, deriv γ t * ((γ t - μ) ^ (m+1+1))⁻¹ := by
    simp only [hG]; exact intervalIntegral.integral_const_mul _ _
  rw [hGeq] at hGzero
  have hm : -((m:ℂ)+1) ≠ 0 := by
    rw [neg_ne_zero]; exact_mod_cast Nat.succ_ne_zero m
  exact (mul_eq_zero.1 hGzero).resolve_left hm

lemma isUnit_det_of_not_mem {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : z ∉ spectrum ℂ A) : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hz
  exact (Matrix.isUnit_iff_isUnit_det _).1 hz

lemma resolvent_expand {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (μ z : ℂ)
    (hz : z ∉ spectrum ℂ A) (hzμ : z ≠ μ) (v : Fin N → ℂ) (k : ℕ)
    (hk : (A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ k *ᵥ v = 0) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ *ᵥ v =
      ∑ j ∈ Finset.range k,
        ((z - μ) ^ (j+1))⁻¹ • ((A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ j *ᵥ v) := by
  set B := A - μ • (1 : Matrix (Fin N) (Fin N) ℂ) with hB
  have hzμ' : z - μ ≠ 0 := sub_ne_zero.2 hzμ
  have hM : z • (1 : Matrix (Fin N) (Fin N) ℂ) - A =
      (z - μ) • (1 : Matrix (Fin N) (Fin N) ℂ) - B := by
    rw [hB, sub_smul]; abel
  have key : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ
      (∑ j ∈ Finset.range k, ((z - μ) ^ (j+1))⁻¹ • (B ^ j *ᵥ v)) = v := by
    rw [hM, Matrix.mulVec_sum]
    have step : ∀ j ∈ Finset.range k, ((z - μ) • (1 : Matrix (Fin N) (Fin N) ℂ) - B) *ᵥ
        (((z - μ) ^ (j+1))⁻¹ • (B ^ j *ᵥ v)) =
        ((z - μ) ^ j)⁻¹ • (B ^ j *ᵥ v) - ((z - μ) ^ (j+1))⁻¹ • (B ^ (j+1) *ᵥ v) := by
      intro j _
      have hs : ((z - μ) ^ (j+1))⁻¹ * (z - μ) = ((z - μ) ^ j)⁻¹ := by
        rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hzμ', mul_one]
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, ← pow_succ', smul_sub, smul_smul, hs]
    rw [Finset.sum_congr rfl step,
      Finset.sum_range_sub' (fun j => ((z - μ) ^ j)⁻¹ • (B ^ j *ᵥ v)) k]
    simp [hk]
  have hdet := isUnit_det_of_not_mem hz
  calc (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ *ᵥ v
      = (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ *ᵥ ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ
          (∑ j ∈ Finset.range k, ((z - μ) ^ (j+1))⁻¹ • (B ^ j *ᵥ v))) := by rw [key]
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

lemma riesz_on_gen {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (γ : ℝ → ℂ) (hγ : IsLoop γ)
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ spectrum ℂ A) (μ : ℂ) (hμ : μ ∈ spectrum ℂ A)
    (v : Fin N → ℂ) (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' A) μ) :
    rieszCurve γ A *ᵥ v = windingNumber γ μ • v := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  set B := A - μ • (1 : Matrix (Fin N) (Fin N) ℂ) with hB
  have hk' : B ^ k *ᵥ v = 0 := by
    have e : Matrix.toLin' A - μ • 1 = Matrix.toLin' B := by
      rw [hB, map_sub, map_smul, Matrix.toLin'_one]; rfl
    rw [e, ← Matrix.toLin'_pow, Matrix.toLin'_apply] at hk
    exact hk
  have hk1 : B ^ (k+1) *ᵥ v = 0 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hk', Matrix.mulVec_zero]
  have hne : ∀ t ∈ Icc (0:ℝ) 1, γ t ≠ μ := fun t ht h => havoid t ht (h ▸ hμ)
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.1.choose_spec.continuousOn
  have hMc : ContinuousOn (fun t => (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹) (Icc 0 1) := by
    intro t ht
    have hdet := isUnit_det_of_not_mem (havoid t ht)
    refine ContinuousAt.comp_continuousWithinAt (continuousAt_matrix_inv _ ?_) ?_
    · rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet.ne_zero
    · exact ((hγc t ht).smul continuousWithinAt_const).sub continuousWithinAt_const
  have hcont : ∀ i l, ContinuousOn
      (fun t => (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l) (Icc 0 1) :=
    fun i l => (continuous_apply l).comp_continuousOn ((continuous_apply i).comp_continuousOn hMc)
  have hcj : ∀ j : ℕ, ContinuousOn (fun t => ((γ t - μ) ^ (j+1))⁻¹) (Icc 0 1) := fun j =>
    ((hγc.sub continuousOn_const).pow _).inv₀ fun t ht => pow_ne_zero _ (sub_ne_zero.2 (hne t ht))
  funext i
  have hR : ∀ t ∈ uIcc (0:ℝ) 1,
      deriv γ t * ∑ l, (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l * v l =
      ∑ j ∈ Finset.range (k+1), deriv γ t * ((γ t - μ) ^ (j+1))⁻¹ * (B ^ j *ᵥ v) i := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have e := congrFun (resolvent_expand A μ (γ t) (havoid t ht) (hne t ht) v (k+1) hk1) i
    rw [Finset.sum_apply] at e
    simp only [Pi.smul_apply, smul_eq_mul] at e
    have e2 : ∑ l, (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l * v l =
        ((γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ *ᵥ v) i := rfl
    rw [e2, e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR' : ∫ t in (0:ℝ)..1,
      deriv γ t * ∑ l, (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l * v l =
      ∫ t in (0:ℝ)..1,
        ∑ j ∈ Finset.range (k+1), deriv γ t * ((γ t - μ) ^ (j+1))⁻¹ * (B ^ j *ᵥ v) i :=
    intervalIntegral.integral_congr hR
  have step1 : ∫ t in (0:ℝ)..1,
      deriv γ t * ∑ l, (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l * v l =
      ∑ l, (∫ t in (0:ℝ)..1,
        deriv γ t * (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l) * v l := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [intervalIntegral.integral_finsetSum (fun l _ => (intble hγ (hcont i l)).mul_const (v l))]
    simp_rw [intervalIntegral.integral_mul_const]
  have step2 : ∫ t in (0:ℝ)..1,
      ∑ j ∈ Finset.range (k+1), deriv γ t * ((γ t - μ) ^ (j+1))⁻¹ * (B ^ j *ᵥ v) i =
      ∑ j ∈ Finset.range (k+1),
        (∫ t in (0:ℝ)..1, deriv γ t * ((γ t - μ) ^ (j+1))⁻¹) * (B ^ j *ᵥ v) i := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (intble hγ (hcj j)).mul_const _)]
    simp_rw [intervalIntegral.integral_mul_const]
  have step3 : ∑ j ∈ Finset.range (k+1),
      (∫ t in (0:ℝ)..1, deriv γ t * ((γ t - μ) ^ (j+1))⁻¹) * (B ^ j *ᵥ v) i =
      (∫ t in (0:ℝ)..1, deriv γ t / (γ t - μ)) * v i := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · simp [div_eq_mul_inv]
    · intro j _
      rw [integral_vanish hγ hne j, zero_mul]
  calc (rieszCurve γ A *ᵥ v) i
      = ∑ l, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ t in (0:ℝ)..1, deriv γ t * (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l) * v l :=
        rfl
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∑ l, (∫ t in (0:ℝ)..1,
            deriv γ t * (γ t • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ i l) * v l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((∫ t in (0:ℝ)..1, deriv γ t / (γ t - μ)) * v i) := by
        rw [← step1, hR', step2, step3]
    _ = (windingNumber γ μ • v) i := by
        simp only [windingNumber, Pi.smul_apply, smul_eq_mul]; ring

theorem main {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ)
    (hSin : Sin ⊆ spectrum ℂ A) (γ : ℝ → ℂ) (hγ : IsLoop γ)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ spectrum ℂ A)
    (hin : ∀ μ ∈ Sin, windingNumber γ μ = 1)
    (hout : ∀ μ ∈ spectrum ℂ A \ Sin, windingNumber γ μ = 0) :
    rieszCurve γ A * rieszCurve γ A = rieszCurve γ A ∧
      LinearMap.range (Matrix.toLin' (rieszCurve γ A)) =
        ⨆ μ ∈ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ ∧
      LinearMap.ker (Matrix.toLin' (rieszCurve γ A)) =
        ⨆ μ ∈ spectrum ℂ A \ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ := by
  set R := rieszCurve γ A with hR
  set S1 := ⨆ μ ∈ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ with hS1
  set S2 := ⨆ μ ∈ spectrum ℂ A \ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ with hS2
  have h1 : ∀ x ∈ S1, Matrix.toLin' R x = x := by
    have hle : S1 ≤ LinearMap.ker (Matrix.toLin' R - LinearMap.id) := by
      refine iSup₂_le fun μ hμ => ?_
      intro y hy
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
        Matrix.toLin'_apply, riesz_on_gen A γ hγ havoid μ (hSin hμ) y hy, hin μ hμ, one_smul]
    intro x hx
    have := hle hx
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
  have h2 : ∀ x ∈ S2, Matrix.toLin' R x = 0 := by
    have hle : S2 ≤ LinearMap.ker (Matrix.toLin' R) := by
      refine iSup₂_le fun μ hμ => ?_
      intro y hy
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, riesz_on_gen A γ hγ havoid μ hμ.1 y hy,
        hout μ hμ, zero_smul]
    exact fun x hx => hle hx
  have hbot : ∀ μ, μ ∉ spectrum ℂ A →
      Module.End.maxGenEigenspace (Matrix.toLin' A) μ = ⊥ := by
    intro μ hμ
    by_contra hne
    apply hμ
    rw [← Matrix.spectrum_toLin']
    exact Module.End.HasEigenvalue.mem_spectrum (Module.End.HasUnifEigenvalue.lt zero_lt_one hne)
  have htop : S1 ⊔ S2 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' A)]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ ∈ spectrum ℂ A
    · by_cases hμ' : μ ∈ Sin
      · exact le_sup_of_le_left (le_iSup₂_of_le μ hμ' le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le μ ⟨hμ, hμ'⟩ le_rfl)
    · rw [hbot μ hμ]; exact bot_le
  have hfx : ∀ x, ∃ a ∈ S1, ∃ b ∈ S2, a + b = x ∧ Matrix.toLin' R x = a := by
    intro x
    have hx : x ∈ S1 ⊔ S2 := by rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [← hab, map_add, h1 a ha, h2 b hb, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, ha, b, hb, -, hx⟩ := hfx x
    rw [LinearMap.comp_apply, hx, h1 a ha]
  · apply le_antisymm
    · rintro y ⟨x, rfl⟩
      obtain ⟨a, ha, b, hb, -, hx⟩ := hfx x
      rw [hx]; exact ha
    · intro y hy
      exact ⟨y, h1 y hy⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨a, ha, b, hb, hab, hxa⟩ := hfx x
      rw [LinearMap.mem_ker] at hx
      rw [hx] at hxa
      rw [← hab, ← hxa, zero_add]; exact hb
    · intro x hx
      exact h2 x hx

end P2M_3dba95e1

theorem solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ)
    (hSin : Sin ⊆ spectrum ℂ A) (γ : ℝ → ℂ) (hγ : IsLoop γ)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ spectrum ℂ A)
    (hin : ∀ μ ∈ Sin, windingNumber γ μ = 1)
    (hout : ∀ μ ∈ spectrum ℂ A \ Sin, windingNumber γ μ = 0) :
    rieszCurve γ A * rieszCurve γ A = rieszCurve γ A ∧
      LinearMap.range (Matrix.toLin' (rieszCurve γ A)) =
        ⨆ μ ∈ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ ∧
      LinearMap.ker (Matrix.toLin' (rieszCurve γ A)) =
        ⨆ μ ∈ spectrum ℂ A \ Sin, Module.End.maxGenEigenspace (Matrix.toLin' A) μ :=
  P2M_3dba95e1.main A Sin hSin γ hγ havoid hin hout
