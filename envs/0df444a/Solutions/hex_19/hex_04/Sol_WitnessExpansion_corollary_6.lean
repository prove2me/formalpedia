-- Prove2me | solution 1 for WitnessExpansion.corollary_6
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:53:41.098042+00:00
-- url     : https://prove2.me/submissions/efb00552-9dd2-42d6-a955-b3ff21fcdb84

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

open scoped MatrixOrder in
theorem trace_mul_nonneg_aux {D : Type} [Fintype D] [DecidableEq D] {A ρ : Matrix D D ℂ}
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (A * ρ).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have h1 : (A * (star B * B)).trace = (B * A * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm A, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem re_trace_le_specNorm {D : Type} [Fintype D] [DecidableEq D] {W ρ : Matrix D D ℂ}
    (hW : W.IsHermitian) (hρ : IsState ρ) :
    (W * ρ).trace.re ≤ specNorm W := by
  have hA : (((specNorm W : ℝ) : ℂ) • (1 : Matrix D D ℂ) - W).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have := hW.eq
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, this]
      simp
    · intro x
      set x' : EuclideanSpace ℂ D := WithLp.toLp 2 x with hx'
      have hq : star x ⬝ᵥ (W *ᵥ x) = inner ℂ x' (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x') := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [hx', dotProduct_comm]
      have hn : star x ⬝ᵥ x = ((‖x'‖ ^ 2 : ℝ) : ℂ) := by
        have := EuclideanSpace.inner_eq_star_dotProduct x' x'
        rw [inner_self_eq_norm_sq_to_K] at this
        simp [hx'] at this ⊢
        rw [this, dotProduct_comm]
      have hle : ‖inner ℂ x' (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x')‖ ≤ specNorm W * ‖x'‖ ^ 2 := by
        calc _ ≤ ‖x'‖ * ‖Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W x'‖ := norm_inner_le_norm _ _
          _ ≤ ‖x'‖ * (specNorm W * ‖x'‖) := by
            gcongr; exact (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W).le_opNorm x'
          _ = _ := by ring
      have hT : IsSelfAdjoint (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) := by
        have : star W = W := hW.eq
        have h2 := map_star (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)) W
        rw [this] at h2
        exact h2.symm
      have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)
      have hc := hsym.conj_inner_sym x' x'
      have hq2 : (starRingEnd ℂ) (star x ⬝ᵥ (W *ᵥ x)) = star x ⬝ᵥ (W *ᵥ x) := by
        rw [hq, inner_conj_symm]
        exact (by simpa using hc : inner ℂ x' ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) x') = inner ℂ ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) x') x').symm
      have him := Complex.conj_eq_iff_im.mp hq2
      have hre : (star x ⬝ᵥ (W *ᵥ x)).re ≤ specNorm W * ‖x'‖ ^ 2 :=
        (Complex.re_le_norm _).trans (hq ▸ hle)
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hn]
      rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.nonneg_iff]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, him]
      constructor
      · linarith
      · simp
  have := trace_mul_nonneg_aux hA hρ.1
  have h2 : ((((specNorm W : ℝ) : ℂ) • (1 : Matrix D D ℂ) - W) * ρ).trace.re = specNorm W - (W*ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, hρ.2]
    simp
  linarith



theorem abs_re_trace_le {D : Type} [Fintype D] [DecidableEq D] {W ρ : Matrix D D ℂ}
    (hW : W.IsHermitian) (hρ : IsState ρ) :
    |(W * ρ).trace.re| ≤ specNorm W := by
  rw [abs_le]
  refine ⟨?_, re_trace_le_specNorm hW hρ⟩
  have h := re_trace_le_specNorm (W := -W) (by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_neg, hW.eq]) hρ
  have h2 : specNorm (-W) = specNorm W := by
    unfold specNorm; rw [map_neg, norm_neg]
  rw [h2, Matrix.neg_mul, Matrix.trace_neg] at h
  simp at h
  linarith

theorem specNorm_pos {D : Type} [Fintype D] [DecidableEq D] {W : Matrix D D ℂ} (hW : W ≠ 0) :
    0 < specNorm W := by
  unfold specNorm
  refine norm_pos_iff.mpr ?_
  intro h
  apply hW
  exact (map_eq_zero_iff _ (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)).injective).mp h

namespace WitnessEnsemble
variable {D : Type} [Fintype D] [DecidableEq D] {F : Set (Matrix D D ℂ)} (E : WitnessEnsemble D F)

theorem W_ne (m : E.Ω) : E.W m ≠ 0 := by
  obtain ⟨ρ, -, -, h⟩ := E.detects m
  intro h0
  rw [h0] at h
  simp at h

theorem fval_eq {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    E.fval ρ m = 1 - (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by
  unfold fval stdW standardize
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, hρ.2, Matrix.smul_mul, Matrix.trace_smul]
  simp

theorem fval_gt {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    1 < E.fval ρ m ↔ (E.W m * ρ).trace.re < 0 := by
  have hp := specNorm_pos (E.W_ne m)
  rw [E.fval_eq hρ]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : 0 ≤ (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by positivity
    linarith
  · intro h
    have : (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hp) h
    linarith

theorem fval_bounds {ρ : Matrix D D ℂ} (hρ : IsState ρ) (m : E.Ω) :
    0 ≤ E.fval ρ m ∧ E.fval ρ m ≤ 2 := by
  have hp := specNorm_pos (E.W_ne m)
  have h := abs_re_trace_le (E.hermitian_W m) hρ
  rw [abs_le] at h
  rw [E.fval_eq hρ]
  have h1 : (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re ≤ 1 := by
    calc _ ≤ (specNorm (E.W m))⁻¹ * specNorm (E.W m) := by gcongr; exact h.2
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h2 : -1 ≤ (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re := by
    calc (-1:ℝ) = (specNorm (E.W m))⁻¹ * (-specNorm (E.W m)) := by field_simp
      _ ≤ _ := by gcongr; exact h.1
  constructor <;> linarith

theorem fval_free_le {σ : Matrix D D ℂ} (hσ : σ ∈ F) (hs : IsState σ) (m : E.Ω) :
    E.fval σ m ≤ 1 := by
  by_contra h
  push_neg at h
  have := (E.fval_gt hs m).mp h
  have := E.nonneg_free m σ hσ
  linarith

end WitnessEnsemble

namespace WitnessEnsemble
variable {D : Type} [Fintype D] [DecidableEq D] {F : Set (Matrix D D ℂ)} (E : WitnessEnsemble D F)

theorem fval_meas {ρ : Matrix D D ℂ} (hρ : IsState ρ) :
    @Measurable E.Ω ℝ E.mΩ _ (E.fval ρ) := by
  letI := E.mΩ
  have hW : Measurable (fun m (i j : D) => E.W m i j) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => E.measurable_W i j))
  have hc1 : Continuous (fun W : D → D → ℂ => specNorm (Matrix.of W : Matrix D D ℂ)) := by
    unfold specNorm
    have : Continuous (fun W : Matrix D D ℂ => Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ) W) :=
      LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
    exact this.norm
  have hc2 : Continuous (fun W : D → D → ℂ => ((Matrix.of W : Matrix D D ℂ) * ρ).trace.re) := by fun_prop
  have h1 := hc1.measurable.comp hW
  have h2 := hc2.measurable.comp hW
  have : E.fval ρ = fun m => 1 - (specNorm (E.W m))⁻¹ * (E.W m * ρ).trace.re :=
    funext fun m => E.fval_eq hρ m
  rw [this]
  exact measurable_const.sub (h1.inv.mul h2)

end WitnessEnsemble

theorem main {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessEnsemble D F)
    (ρ : Matrix D D ℂ) (hρ : ρ ∈ E.detectedInf) :
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ρ ∈ E.detected α := by
  letI := E.mΩ
  haveI := E.isProb
  obtain ⟨hρs, hlt⟩ := hρ
  -- linf bounds
  have hlinf_le : ∀ σ, IsState σ → E.linfNorm σ ≤ 2 := by
    intro σ hs
    unfold WitnessEnsemble.linfNorm essSup
    apply limsup_le_of_le
    · exact IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of ⟨0, fun m => (E.fval_bounds hs m).1⟩)
    · exact Eventually.of_forall fun m => (E.fval_bounds hs m).2
  have hae : ∀ σ, IsState σ → ∀ᵐ m ∂E.μ, E.fval σ m ≤ E.linfNorm σ := by
    intro σ hs
    exact ae_le_essSup (isBoundedUnder_of ⟨2, fun m => (E.fval_bounds hs m).2⟩)
  have hlinf_nn : ∀ σ, IsState σ → 0 ≤ E.linfNorm σ := by
    intro σ hs
    obtain ⟨m, hm⟩ := (hae σ hs).exists
    exact le_trans (E.fval_bounds hs m).1 hm
  have hbdd : BddAbove ((fun σ => E.linfNorm σ) '' F) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact hlinf_le σ (hF hσ)
  have hC0 : 0 ≤ E.thresholdInf := by
    obtain ⟨σ, hσ⟩ := hFne
    exact le_trans (hlinf_nn σ (hF hσ)) (le_csSup hbdd ⟨σ, hσ, rfl⟩)
  -- lp ≤ linf
  have hlp_le : ∀ σ, IsState σ → ∀ α : ℝ, 0 < α → E.lpNorm α σ ≤ E.linfNorm σ := by
    intro σ hs α hα
    have hm := E.fval_meas hs
    have hint : ∀ a : ℝ, 0 ≤ a → Integrable (fun m => (E.fval σ m) ^ a) E.μ := by
      intro a ha
      refine Integrable.of_bound (C := 2 ^ a) ?_ ?_
      · exact (hm.pow_const a).aestronglyMeasurable
      · refine Eventually.of_forall fun m => ?_
        have h0 := (E.fval_bounds hs m).1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 a)]
        exact Real.rpow_le_rpow h0 (E.fval_bounds hs m).2 ha
    have hs0 := hlinf_nn σ hs
    have h1 : ∫ m, (E.fval σ m) ^ α ∂E.μ ≤ ∫ _m, (E.linfNorm σ) ^ α ∂E.μ := by
      refine integral_mono_ae (hint α hα.le) (integrable_const _) ?_
      filter_upwards [hae σ hs] with m hm'
      exact Real.rpow_le_rpow (E.fval_bounds hs m).1 hm' hα.le
    rw [integral_const] at h1
    simp only [probReal_univ, one_smul] at h1
    unfold WitnessEnsemble.lpNorm
    calc _ ≤ ((E.linfNorm σ) ^ α) ^ α⁻¹ :=
          Real.rpow_le_rpow (integral_nonneg fun m => Real.rpow_nonneg (E.fval_bounds hs m).1 _) h1 (inv_nonneg.mpr hα.le)
      _ = _ := Real.rpow_rpow_inv hs0 hα.ne'
  have hthr : ∀ α : ℝ, 0 < α → E.threshold α ≤ E.thresholdInf := by
    intro α hα
    apply csSup_le (hFne.image _)
    rintro _ ⟨σ, hσ, rfl⟩
    exact le_trans (hlp_le σ (hF hσ) α hα) (le_csSup hbdd ⟨σ, hσ, rfl⟩)
  -- choose t1 < t2 < c
  have hc0 : 0 < E.linfNorm ρ := lt_of_le_of_lt hC0 hlt
  obtain ⟨t1, ht1a, ht1b⟩ := exists_between (max_lt hlt hc0)
  obtain ⟨t2, ht2a, ht2b⟩ := exists_between ht1b
  have ht1 : E.thresholdInf < t1 := lt_of_le_of_lt (le_max_left _ _) ht1a
  have ht1p : 0 < t1 := lt_of_le_of_lt (le_max_right _ _) ht1a
  have ht2p : 0 < t2 := ht1p.trans ht2a
  have hm := E.fval_meas hρs
  set A : Set E.Ω := {m | t2 ≤ E.fval ρ m} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hm
  have hpos : E.μ A ≠ 0 := by
    intro h0
    have hae2 : ∀ᵐ m ∂E.μ, E.fval ρ m ≤ t2 := by
      have : ∀ᵐ m ∂E.μ, m ∉ A := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with m hm'
      simp only [hA, Set.mem_setOf_eq, not_le] at hm'
      exact hm'.le
    have : E.linfNorm ρ ≤ t2 := by
      unfold WitnessEnsemble.linfNorm essSup
      apply limsup_le_of_le
      · exact IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of ⟨0, fun m => (E.fval_bounds hρs m).1⟩)
      · exact hae2
    linarith
  set p : ℝ := E.μ.real A with hp
  have hp0 : 0 < p := by
    rw [hp]; exact ENNReal.toReal_pos hpos (measure_ne_top _ _)
  have hlow : ∀ α : ℝ, 0 < α → p ^ α⁻¹ * t2 ≤ E.lpNorm α ρ := by
    intro α hα
    have hint : Integrable (fun m => (E.fval ρ m) ^ α) E.μ := by
      refine Integrable.of_bound (C := 2 ^ α) ?_ ?_
      · exact (hm.pow_const α).aestronglyMeasurable
      · refine Eventually.of_forall fun m => ?_
        have h0 := (E.fval_bounds hρs m).1
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 α)]
        exact Real.rpow_le_rpow h0 (E.fval_bounds hρs m).2 hα.le
    have h1 : ∫ m, A.indicator (fun _ => t2 ^ α) m ∂E.μ ≤ ∫ m, (E.fval ρ m) ^ α ∂E.μ := by
      refine integral_mono (integrable_const _ |>.indicator hAm) hint fun m => ?_
      by_cases hmA : m ∈ A
      · rw [Set.indicator_of_mem hmA]
        exact Real.rpow_le_rpow ht2p.le hmA hα.le
      · rw [Set.indicator_of_notMem hmA]
        exact Real.rpow_nonneg (E.fval_bounds hρs m).1 _
    rw [integral_indicator_const _ hAm] at h1
    simp only [smul_eq_mul] at h1
    unfold WitnessEnsemble.lpNorm
    calc p ^ α⁻¹ * t2 = (p * t2 ^ α) ^ α⁻¹ := by
          rw [Real.mul_rpow hp0.le (Real.rpow_nonneg ht2p.le _), Real.rpow_rpow_inv ht2p.le hα.ne']
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hp0.le (Real.rpow_nonneg ht2p.le _)) h1 (inv_nonneg.mpr hα.le)
  have hlim : Tendsto (fun α : ℝ => p ^ α⁻¹ * t2) atTop (𝓝 (p ^ (0:ℝ) * t2)) := by
    have h0 : Tendsto (fun α : ℝ => α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hcont : ContinuousAt (fun x : ℝ => p ^ x * t2) 0 :=
      ((Real.continuousAt_const_rpow hp0.ne')).mul continuousAt_const
    exact hcont.tendsto.comp h0
  rw [Real.rpow_zero, one_mul] at hlim
  have hev : ∀ᶠ α : ℝ in atTop, t1 < p ^ α⁻¹ * t2 := hlim.eventually (lt_mem_nhds ht2a)
  obtain ⟨α₁, hα₁⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop 0))
  refine ⟨α₁, fun α hα => ?_⟩
  obtain ⟨h1, h2⟩ := hα₁ α hα
  exact ⟨hρs, lt_of_le_of_lt (hthr α h2) (ht1.trans (h1.trans_le (hlow α h2)))⟩

end WitnessExpansion

theorem solution {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ WitnessExpansion.States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessExpansion.WitnessEnsemble D F)
    (ρ : Matrix D D ℂ) (hρ : ρ ∈ E.detectedInf) :
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ρ ∈ E.detected α :=
  WitnessExpansion.main F hF hFne hFc E ρ hρ
