-- Prove2me | solution 1 for ParetoDDO.remark_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:35:08.037678+00:00
-- url     : https://prove2.me/submissions/529f26b3-5500-41f2-bddf-1035e6c75ae7

import Mathlib
import Definitions.hex_5f.hex_27.Def_ParetoDDO_Setting
import Definitions.hex_16.hex_a4.Def_ParetoDDO_Statistic
import Definitions.hex_a3.hex_be.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open ParetoDDO

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

/-- The moment generating function as a lower integral. -/
noncomputable def Lmgf {m0 : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → Vec d) (u : Vec d) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp ⟪u, Y ω⟫) ∂μ

lemma measurable_exp_inner {m : MeasurableSpace Ω} {Y : Ω → Vec d} (hY : Measurable[m] Y)
    (u : Vec d) : Measurable[m] (fun ω => Real.exp ⟪u, Y ω⟫) :=
  Real.measurable_exp.comp (measurable_const.inner hY)

lemma integrable_iff_Lmgf {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) :
    Integrable (fun ω => Real.exp ⟪u, Y ω⟫) μ ↔ Lmgf μ Y u ≠ ⊤ := by
  have hnn : 0 ≤ᵐ[μ] fun ω => Real.exp ⟪u, Y ω⟫ := ae_of_all _ fun _ => (Real.exp_pos _).le
  constructor
  · intro h
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp h.2).ne
  · intro h
    exact ⟨(measurable_exp_inner hY u).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr h.lt_top⟩

lemma Lmgf_pos {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Vec d} (hY : Measurable Y) (u : Vec d) : 0 < Lmgf μ Y u := by
  unfold Lmgf
  rw [lintegral_pos_iff_support (measurable_exp_inner hY u).ennreal_ofReal]
  have : Function.support (fun ω => ENNReal.ofReal (Real.exp ⟪u, Y ω⟫)) = Set.univ := by
    ext ω; simp [Real.exp_pos]
  rw [this]; simp

lemma logMGF_eq {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) :
    logMGF μ Y u = if Lmgf μ Y u = ⊤ then ⊤ else ((Real.log (Lmgf μ Y u).toReal : ℝ) : EReal) := by
  unfold logMGF
  by_cases h : Integrable (fun ω => Real.exp ⟪u, Y ω⟫) μ
  · have h' := (integrable_iff_Lmgf hY u).mp h
    rw [if_pos h, if_neg h']
    have : ENNReal.ofReal (∫ ω, Real.exp ⟪u, Y ω⟫ ∂μ) = Lmgf μ Y u :=
      ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => (Real.exp_pos _).le)
    rw [← this, ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  · have h' : Lmgf μ Y u = ⊤ := by
      by_contra hne; exact h ((integrable_iff_Lmgf hY u).mpr hne)
    rw [if_neg h, if_pos h']

lemma logMGF_ne_top_iff {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) : logMGF μ Y u ≠ ⊤ ↔ Lmgf μ Y u ≠ ⊤ := by
  rw [logMGF_eq hY u]
  by_cases h : Lmgf μ Y u = ⊤
  · simp [h]
  · simp [h]

lemma logMGF_toReal {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (u : Vec d) (h : Lmgf μ Y u ≠ ⊤) :
    logMGF μ Y u = ((Real.log (Lmgf μ Y u).toReal : ℝ) : EReal) := by
  rw [logMGF_eq hY u, if_neg h]

/-- Change of measure for functions measurable with respect to a sub-σ-algebra. -/
lemma lintegral_change {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ ν : @Measure Ω m0}
    {w : Ω → ℝ≥0∞} (hw : Measurable[m] w)
    (h : ∀ A, MeasurableSet[m] A → μ A = ∫⁻ ω in A, w ω ∂ν) {f : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ ω, f ω * w ω ∂ν := by
  have htrim : μ.trim hm = (ν.trim hm).withDensity w := by
    refine @Measure.ext Ω m _ _ (fun A hA => ?_)
    rw [trim_measurableSet_eq hm hA, withDensity_apply _ hA, restrict_trim hm _ hA,
      lintegral_trim hm hw, h A hA]
  rw [← lintegral_trim hm hf, htrim, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_trim hm (hw.mul hf)]
  simp [mul_comm]

/-- The exponential-family density: the moment generating functions of `P θ` and of the
baseline are related by a shift. -/
lemma Lmgf_shift {m0 : MeasurableSpace Ω} {m : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (Ŝ : ℕ → Ω → Vec d) (hadapt : ∀ T, 1 ≤ T → Measurable[histSigma ξ T] (Ŝ T))
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (θ : Vec d) (hθ : θ ∈ Θ) (T : ℕ) (hT : 1 ≤ T) (u : Vec d) :
    Lmgf (P θ) (Ŝ T) u =
      ENNReal.ofReal (Real.exp (-(logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal)) *
        Lmgf (P θbar) (Ŝ T) (u + (T : ℝ) • g θ) := by
  have hYm := hadapt T hT
  have hm := histSigma_le hξ T
  set a := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal with ha
  have hw : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal
      (Real.exp (⟪(T : ℝ) • g θ, Ŝ T ω⟫ - a))) := by
    have h1 : Measurable[histSigma ξ T] (fun ω => ⟪(T : ℝ) • g θ, Ŝ T ω⟫ - a) :=
      (measurable_const.inner hYm).sub_const a
    exact (Real.measurable_exp.comp h1).ennreal_ofReal
  have hf : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal (Real.exp ⟪u, Ŝ T ω⟫)) :=
    (measurable_exp_inner hYm u).ennreal_ofReal
  unfold Lmgf
  rw [lintegral_change hm hw (h41.density θ hθ T hT) hf]
  rw [← lintegral_const_mul _ ((measurable_exp_inner (hYm.mono hm le_rfl) _).ennreal_ofReal)]
  congr 1
  ext ω
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, inner_add_left]
  congr 2
  ring

end ParetoDDO.Aux

open ParetoDDO.Aux

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

lemma setLintegral_change {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ ν : @Measure Ω m0}
    {w : Ω → ℝ≥0∞} (hw : Measurable[m] w)
    (h : ∀ A, MeasurableSet[m] A → μ A = ∫⁻ ω in A, w ω ∂ν) {f : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) (A : Set Ω) (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, f ω ∂μ = ∫⁻ ω in A, f ω * w ω ∂ν := by
  rw [← lintegral_indicator (hm A hA), ← lintegral_indicator (hm A hA),
    lintegral_change hm hw h (hf.indicator hA)]
  congr 1
  ext ω
  by_cases hω : ω ∈ A <;> simp [hω]

/-- Equation (E.3): finiteness, value of the normalizing constant, and the density. -/
lemma E3 {m0 : MeasurableSpace Ω} {m : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (Ŝ : ℕ → Ω → Vec d) (hadapt : ∀ T, 1 ≤ T → Measurable[histSigma ξ T] (Ŝ T))
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (θ θ' : Vec d) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (T : ℕ) (hT : 1 ≤ T) :
    logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ')) ≠ ⊤ ∧
      (∀ A : Set Ω, MeasurableSet[histSigma ξ T] A →
        P θ A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (⟪g θ - g θ', (T : ℝ) • Ŝ T ω⟫ -
          (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal)) ∂(P θ')) ∧
      (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal =
      (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal -
        (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ')).toReal := by
  have hYm := hadapt T hT
  have hm := histSigma_le hξ T
  have hY : Measurable (Ŝ T) := hYm.mono hm le_rfl
  haveI := hprob θbar h41.base_mem
  have hLθ : Lmgf (P θbar) (Ŝ T) ((T : ℝ) • g θ) ≠ ⊤ :=
    (logMGF_ne_top_iff hY _).mp (h41.mem_dom θ hθ T hT)
  have hshift := Lmgf_shift ξ hξ P Θ Ŝ hadapt θbar g h41 θ' hθ' T hT ((T : ℝ) • (g θ - g θ'))
  have hsum : (T : ℝ) • (g θ - g θ') + (T : ℝ) • g θ' = (T : ℝ) • g θ := by
    rw [smul_sub]; abel
  rw [hsum] at hshift
  have hfin : Lmgf (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ')) ≠ ⊤ := by
    rw [hshift]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLθ
  have hval : (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal =
      (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal -
        (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ')).toReal := by
    rw [logMGF_toReal hY _ hfin, logMGF_toReal hY _ hLθ, EReal.toReal_coe, EReal.toReal_coe,
      hshift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne'
        (ENNReal.toReal_pos (Lmgf_pos hY _).ne' hLθ).ne', Real.log_exp]
    ring
  refine ⟨(logMGF_ne_top_iff hY _).mpr hfin, ?_, hval⟩
  intro A hA
  rw [hval]
  set a := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ)).toReal
  set a' := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ')).toReal
  have hw : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal
      (Real.exp (⟪(T : ℝ) • g θ', Ŝ T ω⟫ - a'))) :=
    (Real.measurable_exp.comp ((measurable_const.inner hYm).sub_const a')).ennreal_ofReal
  have hf : Measurable[histSigma ξ T] (fun ω => ENNReal.ofReal
      (Real.exp (⟪g θ - g θ', (T : ℝ) • Ŝ T ω⟫ - (a - a')))) :=
    (Real.measurable_exp.comp
      ((measurable_const.inner (hYm.const_smul (T : ℝ))).sub_const _)).ennreal_ofReal
  rw [setLintegral_change hm hw (h41.density θ' hθ' T hT) hf A hA, h41.density θ hθ T hT A hA]
  congr 1
  ext ω
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_left]
  ring

lemma logMGF_coe_toReal {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d} {u : Vec d}
    (h : logMGF μ Y u ≠ ⊤) : logMGF μ Y u = (((logMGF μ Y u).toReal : ℝ) : EReal) := by
  unfold logMGF at h ⊢
  split_ifs with hi
  · simp
  · simp [hi] at h

end ParetoDDO.Aux

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

lemma logMGF_coe_toReal' {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d} {u : Vec d}
    (h : logMGF μ Y u ≠ ⊤) : logMGF μ Y u = (((logMGF μ Y u).toReal : ℝ) : EReal) := by
  unfold logMGF at h ⊢
  split_ifs with hi
  · simp
  · simp [hi] at h

/-- Chernoff bound. -/
lemma chernoff {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d} (hY : Measurable Y)
    (w : Vec d) (a : ℝ) :
    μ {ω | a ≤ ⟪w, Y ω⟫} ≤ ENNReal.ofReal (Real.exp (-a)) * Lmgf μ Y w := by
  have hmark : ENNReal.ofReal (Real.exp a) *
      μ {ω | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp ⟪w, Y ω⟫)} ≤ Lmgf μ Y w :=
    mul_meas_ge_le_lintegral (μ := μ) (measurable_exp_inner hY w).ennreal_ofReal
      (ENNReal.ofReal (Real.exp a))
  have hsub : {ω | a ≤ ⟪w, Y ω⟫} ⊆
      {ω | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp ⟪w, Y ω⟫)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω)
  calc μ {ω | a ≤ ⟪w, Y ω⟫}
      = ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp a) *
          μ {ω | a ≤ ⟪w, Y ω⟫}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp a) *
          μ {ω | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp ⟪w, Y ω⟫)}) := by
        gcongr
    _ ≤ _ := by gcongr

lemma L_zero {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → Vec d) (hY : ∀ T, 1 ≤ T → Measurable (Y T)) (L : Vec d → EReal)
    (htend : ∀ u : Vec d, Tendsto (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF μ (Y T) ((T : ℝ) • u)) atTop (𝓝 (L u))) : L 0 = 0 := by
  have h := htend 0
  have h0 : ∀ᶠ T : ℕ in atTop, (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF μ (Y T) ((T : ℝ) • (0 : Vec d)) = 0 := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hL : Lmgf μ (Y T) ((T : ℝ) • (0 : Vec d)) = 1 := by simp [Lmgf]
    rw [logMGF_toReal (hY T hT) _ (by rw [hL]; simp), hL]; simp
  exact tendsto_nhds_unique (h.congr' h0) tendsto_const_nhds

/-- One-sided weak law in a fixed direction, from the Chernoff bound. -/
lemma dir_bound {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → Vec d) (hY : ∀ T, 1 ≤ T → Measurable (Y T)) (L : Vec d → EReal)
    (hfin : ∀ T : ℕ, 1 ≤ T → ∀ u : Vec d, logMGF μ (Y T) u ≠ ⊤)
    (htend : ∀ u : Vec d, Tendsto (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF μ (Y T) ((T : ℝ) • u)) atTop (𝓝 (L u)))
    (hnb : ∀ u, L u ≠ ⊥)
    (h0 : (0 : Vec d) ∈ interior {u | L u ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun v => (L v).toReal) 0)
    (e : Vec d) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T => μ {ω | ε ≤ ⟪e, Y T ω - gradient (fun v => (L v).toReal) 0⟫}) atTop
      (𝓝 0) := by
  set f : Vec d → ℝ := fun v => (L v).toReal with hf
  set s := gradient f 0 with hs
  have hL0 : L 0 = 0 := L_zero Y hY L htend
  have hf0 : f 0 = 0 := by simp [hf, hL0]
  have hgrad : HasGradientAt f s 0 := hdiff.hasGradientAt
  have hderiv : HasDerivAt (fun t : ℝ => f (t • e)) ⟪s, e⟫ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have h3 : HasFDerivAt f ((InnerProductSpace.toDual ℝ (Vec d)) s) ((0 : ℝ) • e) := by
      simpa using hgrad.hasFDerivAt
    have := h3.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (f ∘ fun t : ℝ => t • e) ⟪s, e⟫ 0 := by simpa using this
    exact h4
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv).bound
    (show (0 : ℝ) < ε / 4 by positivity)
  have hint : ∀ᶠ t : ℝ in 𝓝 0, t • e ∈ interior {u | L u ≠ ⊤} := by
    have hc : ContinuousAt (fun t : ℝ => t • e) 0 := by fun_prop
    apply hc.eventually_mem
    simpa using isOpen_interior.mem_nhds h0
  obtain ⟨t, ⟨hlo_t, hint_t⟩, htpos⟩ :=
    (((hlo.and hint).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have htpos' : 0 < t := htpos
  simp only [zero_add, zero_smul, hf0, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hlo_t
  have hfte : f (t • e) ≤ t * ⟪s, e⟫ + t * (ε / 4) := by
    have := (abs_le.mp hlo_t).2
    rw [abs_of_pos htpos'] at this
    linarith
  have hnt : L (t • e) ≠ ⊤ := interior_subset hint_t
  set lam : ℕ → ℝ := fun T => (logMGF μ (Y T) ((T : ℝ) • (t • e))).toReal with hlam
  have hreal : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * lam T) atTop (𝓝 (f (t • e))) := by
    rw [← EReal.tendsto_coe, hf]
    simp only
    rw [EReal.coe_toReal hnt (hnb _)]
    refine (htend (t • e)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [EReal.coe_mul, ← logMGF_coe_toReal' (hfin T hT _)]
  have hev : ∀ᶠ T : ℕ in atTop, (T : ℝ)⁻¹ * lam T < t * ⟪s, e⟫ + t * (ε / 2) :=
    (tendsto_order.1 hreal).2 _ (by nlinarith)
  have hbd : ∀ᶠ T : ℕ in atTop, μ {ω | ε ≤ ⟪e, Y T ω - s⟫} ≤
      ENNReal.ofReal (Real.exp (-((T : ℝ) * (t * ε / 2)))) := by
    filter_upwards [hev, eventually_ge_atTop 1] with T hT hT1
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
    have hYT := hY T hT1
    set a : ℝ := (T : ℝ) * t * (⟪e, s⟫ + ε) with ha
    have hsub : {ω | ε ≤ ⟪e, Y T ω - s⟫} ⊆ {ω | a ≤ ⟪(T : ℝ) • (t • e), Y T ω⟫} := by
      intro ω hω
      have hω' : ε ≤ ⟪e, Y T ω - s⟫ := hω
      show a ≤ ⟪(T : ℝ) • (t • e), Y T ω⟫
      rw [real_inner_smul_left, real_inner_smul_left]
      rw [inner_sub_right] at hω'
      have : (T : ℝ) * t * (⟪e, s⟫ + ε) ≤ (T : ℝ) * t * ⟪e, Y T ω⟫ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [ha]; linarith
    have hLfin : Lmgf μ (Y T) ((T : ℝ) • (t • e)) ≠ ⊤ :=
      (logMGF_ne_top_iff hYT _).mp (hfin T hT1 _)
    have hLeq : Lmgf μ (Y T) ((T : ℝ) • (t • e)) = ENNReal.ofReal (Real.exp (lam T)) := by
      rw [hlam]
      simp only
      rw [logMGF_toReal hYT _ hLfin, EReal.toReal_coe,
        Real.exp_log (ENNReal.toReal_pos (Lmgf_pos hYT _).ne' hLfin),
        ENNReal.ofReal_toReal hLfin]
    calc μ {ω | ε ≤ ⟪e, Y T ω - s⟫} ≤ μ {ω | a ≤ ⟪(T : ℝ) • (t • e), Y T ω⟫} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (-a)) * Lmgf μ (Y T) ((T : ℝ) • (t • e)) :=
          chernoff hYT _ _
      _ = ENNReal.ofReal (Real.exp (-a + lam T)) := by
          rw [hLeq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      _ ≤ ENNReal.ofReal (Real.exp (-((T : ℝ) * (t * ε / 2)))) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have h1 : lam T < (T : ℝ) * (t * ⟪s, e⟫ + t * (ε / 2)) := by
            have := mul_lt_mul_of_pos_left hT hTpos
            rwa [← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul] at this
          have hcomm : ⟪e, s⟫ = ⟪s, e⟫ := real_inner_comm _ _
          rw [ha, hcomm]
          ring_nf at h1 ⊢
          linarith
  have hzero : Tendsto (fun T : ℕ => ENNReal.ofReal (Real.exp (-((T : ℝ) * (t * ε / 2)))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ => -((T : ℝ) * (t * ε / 2))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    have := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h1)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => by simp) hbd

lemma exists_coord_ge (x : Vec d) (ε : ℝ) (hε : 0 < ε) (h : ε ≤ ‖x‖) :
    ∃ i, ε / (d + 1) ≤ |x i| := by
  by_contra hcon
  push Not at hcon
  set c : ℝ := ε / (d + 1) with hc
  have hcpos : 0 < c := by positivity
  have hεc : ε = c * (d + 1) := by rw [hc]; field_simp
  have hsq : ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  have hle : ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcon i).le 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hlt : ‖x‖ ^ 2 < ε ^ 2 := by
    rw [hsq, hεc]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [sq_nonneg c, mul_pos hcpos hcpos]
  have := lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  linarith

/-- Weak law of large numbers from differentiability of the limiting log-mgf at the origin. -/
lemma weak_law {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → Vec d) (hY : ∀ T, 1 ≤ T → Measurable (Y T)) (L : Vec d → EReal)
    (hfin : ∀ T : ℕ, 1 ≤ T → ∀ u : Vec d, logMGF μ (Y T) u ≠ ⊤)
    (htend : ∀ u : Vec d, Tendsto (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF μ (Y T) ((T : ℝ) • u)) atTop (𝓝 (L u)))
    (hnb : ∀ u, L u ≠ ⊥)
    (h0 : (0 : Vec d) ∈ interior {u | L u ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun v => (L v).toReal) 0) :
    TendstoInMeasure μ Y atTop (fun _ => gradient (fun v => (L v).toReal) 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  set s := gradient (fun v => (L v).toReal) 0 with hs
  set c : ℝ := ε / (d + 1) with hc
  have hcpos : 0 < c := by positivity
  set A : Fin d → ℕ → Set Ω := fun i T =>
    {ω | c ≤ ⟪EuclideanSpace.single i (1 : ℝ), Y T ω - s⟫} with hA
  set B : Fin d → ℕ → Set Ω := fun i T =>
    {ω | c ≤ ⟪-EuclideanSpace.single i (1 : ℝ), Y T ω - s⟫} with hB
  have hAt : ∀ i, Tendsto (fun T => μ (A i T)) atTop (𝓝 0) := fun i =>
    dir_bound Y hY L hfin htend hnb h0 hdiff _ c hcpos
  have hBt : ∀ i, Tendsto (fun T => μ (B i T)) atTop (𝓝 0) := fun i =>
    dir_bound Y hY L hfin htend hnb h0 hdiff _ c hcpos
  have hsum : Tendsto (fun T => ∑ i, (μ (A i T) + μ (B i T))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => (hAt i).add (hBt i))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => by simp) (fun T => ?_)
  have hsub : {ω | ε ≤ ‖Y T ω - s‖} ⊆ ⋃ i, (A i T ∪ B i T) := by
    intro ω hω
    obtain ⟨i, hi⟩ := exists_coord_ge (Y T ω - s) ε hε hω
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have h1 : ⟪EuclideanSpace.single i (1 : ℝ), Y T ω - s⟫ = (Y T ω - s) i := by
      simp [EuclideanSpace.inner_single_left]
    rcases le_abs.mp hi with h | h
    · left
      show c ≤ ⟪EuclideanSpace.single i (1 : ℝ), Y T ω - s⟫
      rw [h1]; exact h
    · right
      show c ≤ ⟪-EuclideanSpace.single i (1 : ℝ), Y T ω - s⟫
      rw [inner_neg_left, h1]; exact h
  calc μ {ω | ε ≤ ‖Y T ω - s‖} ≤ μ (⋃ i, (A i T ∪ B i T)) := measure_mono hsub
    _ ≤ ∑ i, μ (A i T ∪ B i T) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, (μ (A i T) + μ (B i T)) := Finset.sum_le_sum fun i _ => measure_union_le _ _

end ParetoDDO.Aux

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

/-- `Λ(η, θ')` is finite at the tilt `η = g θ₀ - g θ'`, and it is the limit of the normalized
log-moment generating functions as real numbers. -/
lemma tilt_finite {m0 : MeasurableSpace Ω} {m : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (Ŝ : ℕ → Ω → Vec d) (hadapt : ∀ T, 1 ≤ T → Measurable[histSigma ξ T] (Ŝ T))
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ₀ θ' : Vec d) (hθ₀ : θ₀ ∈ Θ) (hθ' : θ' ∈ Θ) :
    ∃ ℓ : ℝ, Λ (g θ₀ - g θ') θ' = (ℓ : EReal) ∧
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ *
        (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ'))).toReal) atTop (𝓝 ℓ) := by
  have h1 := h42.tendsto θ' hθ' (g θ₀ - g θ')
  have h2 := h42.tendsto θ₀ hθ₀ (g θ' - g θ₀)
  have hf : ∀ T : ℕ, 1 ≤ T → (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ')) = (((T : ℝ)⁻¹ *
        (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ'))).toReal : ℝ) : EReal) := by
    intro T hT
    have h := (E3 ξ hξ P Θ hprob Ŝ hadapt θbar g h41 θ₀ θ' hθ₀ hθ' T hT).1
    rw [EReal.coe_mul, ← logMGF_coe_toReal h]
  have hg : ∀ T : ℕ, 1 ≤ T → (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ₀) (Ŝ T) ((T : ℝ) • (g θ' - g θ₀)) = -((((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ'))) := by
    intro T hT
    have ha := E3 ξ hξ P Θ hprob Ŝ hadapt θbar g h41 θ₀ θ' hθ₀ hθ' T hT
    have hb := E3 ξ hξ P Θ hprob Ŝ hadapt θbar g h41 θ' θ₀ hθ' hθ₀ T hT
    rw [hf T hT, logMGF_coe_toReal hb.1, ← EReal.coe_mul, ← EReal.coe_neg, hb.2.2, ha.2.2]
    congr 1
    ring
  have h3 : Tendsto (fun T : ℕ => -((((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ')))) atTop (𝓝 (Λ (g θ' - g θ₀) θ₀)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT using hg T hT
  have h4 : Tendsto (fun T : ℕ => -((((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ₀ - g θ')))) atTop (𝓝 (-Λ (g θ₀ - g θ') θ')) :=
    (continuous_neg.tendsto _).comp h1
  have heq := tendsto_nhds_unique h3 h4
  have hnt : Λ (g θ₀ - g θ') θ' ≠ ⊤ := by
    intro htop
    rw [htop, EReal.neg_top] at heq
    exact h42.ne_bot θ₀ hθ₀ _ heq
  have hnb := h42.ne_bot θ' hθ' (g θ₀ - g θ')
  refine ⟨(Λ (g θ₀ - g θ') θ').toReal, (EReal.coe_toReal hnt hnb).symm, ?_⟩
  rw [← EReal.tendsto_coe, EReal.coe_toReal hnt hnb]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT using hf T hT

end ParetoDDO.Aux

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

lemma norm_le_sum_abs (x : Vec d) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  set A := ∑ i, |x i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∑ i, ‖x i‖ ^ 2 ≤ A ^ 2 := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, |x i| * A := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ i)) (abs_nonneg _)
      _ = A ^ 2 := by rw [← Finset.sum_mul, sq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √(A ^ 2) := Real.sqrt_le_sqrt h1
    _ = A := Real.sqrt_sq hA0

lemma integrable_exp_of_fin {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hfin : ∀ u : Vec d, logMGF μ Y u ≠ ⊤) (u : Vec d) :
    Integrable (fun ω => Real.exp ⟪u, Y ω⟫) μ := by
  have := hfin u
  unfold logMGF at this
  by_contra h
  simp [h] at this

lemma integrable_of_fin {m0 : MeasurableSpace Ω} {μ : Measure Ω} {Y : Ω → Vec d}
    (hY : Measurable Y) (hfin : ∀ u : Vec d, logMGF μ Y u ≠ ⊤) : Integrable Y μ := by
  have hg : Integrable (fun ω => ∑ i : Fin d,
      (Real.exp ⟪EuclideanSpace.single i (1 : ℝ), Y ω⟫ +
        Real.exp ⟪-EuclideanSpace.single i (1 : ℝ), Y ω⟫)) μ :=
    integrable_finsetSum _ fun i _ =>
      (integrable_exp_of_fin hfin _).add (integrable_exp_of_fin hfin _)
  refine hg.mono' hY.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  refine (norm_le_sum_abs (Y ω)).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : ⟪EuclideanSpace.single i (1 : ℝ), Y ω⟫ = Y ω i := by
    simp [EuclideanSpace.inner_single_left]
  rw [inner_neg_left, h1]
  rcases abs_cases (Y ω i) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    linarith [Real.add_one_le_exp (Y ω i), Real.exp_pos (-(Y ω i))]
  · rw [h]
    linarith [Real.add_one_le_exp (-(Y ω i)), Real.exp_pos (Y ω i)]

/-- Jensen's inequality for the exponential. -/
lemma jensen_log {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Vec d} (hfin : ∀ u : Vec d, logMGF μ Y u ≠ ⊤)
    (hint : Integrable Y μ) (w : Vec d) :
    ⟪w, ∫ ω, Y ω ∂μ⟫ ≤ (logMGF μ Y w).toReal := by
  have hexp := integrable_exp_of_fin hfin w
  have hX : Integrable (fun ω => ⟪w, Y ω⟫) μ := hint.const_inner w
  have hval : logMGF μ Y w = ((Real.log (∫ ω, Real.exp ⟪w, Y ω⟫ ∂μ) : ℝ) : EReal) := by
    unfold logMGF; rw [if_pos hexp]
  rw [hval, EReal.toReal_coe, ← integral_inner hint w]
  set mm := ∫ ω, ⟪w, Y ω⟫ ∂μ with hmm
  have hpos : 0 < ∫ ω, Real.exp ⟪w, Y ω⟫ ∂μ := integral_exp_pos hexp
  rw [Real.le_log_iff_exp_le hpos]
  have hlin : Integrable (fun ω => Real.exp mm * (⟪w, Y ω⟫ - mm + 1)) μ :=
    ((hX.sub (integrable_const mm)).add (integrable_const 1)).const_mul _
  have hle : ∫ ω, Real.exp mm * (⟪w, Y ω⟫ - mm + 1) ∂μ ≤ ∫ ω, Real.exp ⟪w, Y ω⟫ ∂μ := by
    refine integral_mono hlin hexp fun ω => ?_
    have h1 := Real.add_one_le_exp (⟪w, Y ω⟫ - mm)
    have h2 : Real.exp ⟪w, Y ω⟫ = Real.exp mm * Real.exp (⟪w, Y ω⟫ - mm) := by
      rw [← Real.exp_add]; congr 1; ring
    show Real.exp mm * (⟪w, Y ω⟫ - mm + 1) ≤ Real.exp ⟪w, Y ω⟫
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have heq : ∫ ω, Real.exp mm * (⟪w, Y ω⟫ - mm + 1) ∂μ = Real.exp mm := by
    have hXm : Integrable (fun ω => ⟪w, Y ω⟫ - mm) μ := hX.sub (integrable_const mm)
    rw [integral_const_mul, integral_add hXm (integrable_const 1),
      integral_sub hX (integrable_const mm)]
    simp [← hmm]
  rw [heq] at hle
  exact hle

/-- A small step `t > 0` at which the normalized log-mgf is close to its linearization. -/
lemma exists_small_t {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → Vec d) (hY : ∀ T, 1 ≤ T → Measurable (Y T)) (L : Vec d → EReal)
    (hfin : ∀ T : ℕ, 1 ≤ T → ∀ u : Vec d, logMGF μ (Y T) u ≠ ⊤)
    (htend : ∀ u : Vec d, Tendsto (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF μ (Y T) ((T : ℝ) • u)) atTop (𝓝 (L u)))
    (hnb : ∀ u, L u ≠ ⊥)
    (h0 : (0 : Vec d) ∈ interior {u | L u ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun v => (L v).toReal) 0)
    (e : Vec d) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ T : ℕ in atTop,
      (T : ℝ)⁻¹ * (logMGF μ (Y T) ((T : ℝ) • (t • e))).toReal <
        t * ⟪gradient (fun v => (L v).toReal) 0, e⟫ + t * (ε / 2) := by
  set f : Vec d → ℝ := fun v => (L v).toReal with hf
  set s := gradient f 0 with hs
  have hL0 : L 0 = 0 := L_zero Y hY L htend
  have hf0 : f 0 = 0 := by simp [hf, hL0]
  have hgrad : HasGradientAt f s 0 := hdiff.hasGradientAt
  have hderiv : HasDerivAt (fun t : ℝ => f (t • e)) ⟪s, e⟫ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have h3 : HasFDerivAt f ((InnerProductSpace.toDual ℝ (Vec d)) s) ((0 : ℝ) • e) := by
      simpa using hgrad.hasFDerivAt
    have := h3.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (f ∘ fun t : ℝ => t • e) ⟪s, e⟫ 0 := by simpa using this
    exact h4
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv).bound
    (show (0 : ℝ) < ε / 4 by positivity)
  have hint : ∀ᶠ t : ℝ in 𝓝 0, t • e ∈ interior {u | L u ≠ ⊤} := by
    have hc : ContinuousAt (fun t : ℝ => t • e) 0 := by fun_prop
    apply hc.eventually_mem
    simpa using isOpen_interior.mem_nhds h0
  obtain ⟨t, ⟨hlo_t, hint_t⟩, htpos⟩ :=
    (((hlo.and hint).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have htpos' : 0 < t := htpos
  simp only [zero_add, zero_smul, hf0, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hlo_t
  have hfte : f (t • e) ≤ t * ⟪s, e⟫ + t * (ε / 4) := by
    have := (abs_le.mp hlo_t).2
    rw [abs_of_pos htpos'] at this
    linarith
  have hnt : L (t • e) ≠ ⊤ := interior_subset hint_t
  set lam : ℕ → ℝ := fun T => (logMGF μ (Y T) ((T : ℝ) • (t • e))).toReal with hlam
  have hreal : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * lam T) atTop (𝓝 (f (t • e))) := by
    rw [← EReal.tendsto_coe, hf]
    simp only
    rw [EReal.coe_toReal hnt (hnb _)]
    refine (htend (t • e)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [EReal.coe_mul, ← logMGF_coe_toReal' (hfin T hT _)]
  exact ⟨t, htpos', (tendsto_order.1 hreal).2 _ (by nlinarith)⟩

/-- One-sided convergence of the means in a fixed direction. -/
lemma mean_dir {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → Vec d) (hY : ∀ T, 1 ≤ T → Measurable (Y T)) (L : Vec d → EReal)
    (hfin : ∀ T : ℕ, 1 ≤ T → ∀ u : Vec d, logMGF μ (Y T) u ≠ ⊤)
    (htend : ∀ u : Vec d, Tendsto (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) *
      logMGF μ (Y T) ((T : ℝ) • u)) atTop (𝓝 (L u)))
    (hnb : ∀ u, L u ≠ ⊥)
    (h0 : (0 : Vec d) ∈ interior {u | L u ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun v => (L v).toReal) 0)
    (e : Vec d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      ⟪e, (∫ ω, Y T ω ∂μ) - gradient (fun v => (L v).toReal) 0⟫ < ε := by
  obtain ⟨t, htpos, hev⟩ := exists_small_t Y hY L hfin htend hnb h0 hdiff e ε hε
  filter_upwards [hev, eventually_ge_atTop 1] with T hT hT1
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hj := jensen_log (μ := μ) (hfin T hT1) (integrable_of_fin (hY T hT1) (hfin T hT1))
    ((T : ℝ) • (t • e))
  rw [real_inner_smul_left, real_inner_smul_left] at hj
  set lamT := (logMGF μ (Y T) ((T : ℝ) • (t • e))).toReal
  set s := gradient (fun v => (L v).toReal) 0
  have h1 : lamT < (T : ℝ) * (t * ⟪s, e⟫ + t * (ε / 2)) := by
    have := mul_lt_mul_of_pos_left hT hTpos
    rwa [← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul] at this
  have h2 : (T : ℝ) * (t * ⟪e, ∫ ω, Y T ω ∂μ⟫) < (T : ℝ) * (t * (⟪s, e⟫ + ε / 2)) := by
    calc (T : ℝ) * (t * ⟪e, ∫ ω, Y T ω ∂μ⟫) ≤ lamT := hj
      _ < (T : ℝ) * (t * ⟪s, e⟫ + t * (ε / 2)) := h1
      _ = (T : ℝ) * (t * (⟪s, e⟫ + ε / 2)) := by ring
  have h3 := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h2 hTpos.le) htpos.le
  rw [inner_sub_right]
  linarith [real_inner_comm e s]

end ParetoDDO.Aux

namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

/-- The limiting log-mgf of `θ'` is a shift of that of `θ₀`. -/
lemma Lambda_shift {m0 : MeasurableSpace Ω} {m : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (Ŝ : ℕ → Ω → Vec d) (hadapt : ∀ T, 1 ≤ T → Measurable[histSigma ξ T] (Ŝ T))
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ₀ θ' : Vec d) (hθ₀ : θ₀ ∈ Θ) (hθ' : θ' ∈ Θ) (u : Vec d) :
    Λ u θ' = Λ (u - (g θ₀ - g θ')) θ₀ + Λ (g θ₀ - g θ') θ' := by
  obtain ⟨ℓ, hℓ, hlim⟩ := tilt_finite ξ hξ P Θ hprob Ŝ hadapt θbar g h41 Λ h42 θ₀ θ' hθ₀ hθ'
  rw [hℓ]
  set η := g θ₀ - g θ' with hη
  have h1 := h42.tendsto θ' hθ' u
  have h0 := h42.tendsto θ₀ hθ₀ (u - η)
  have hb : Tendsto (fun T : ℕ => (((T : ℝ)⁻¹ *
      (logMGF (P θ') (Ŝ T) ((T : ℝ) • η)).toReal : ℝ) : EReal)) atTop (𝓝 (ℓ : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hlim
  have hsum := (EReal.continuousAt_add (p := (Λ (u - η) θ₀, (ℓ : EReal)))
    (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).tendsto.comp
    (h0.prodMk_nhds hb)
  refine tendsto_nhds_unique h1 (hsum.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hYm := hadapt T hT
  have hY : Measurable (Ŝ T) := hYm.mono (histSigma_le hξ T) le_rfl
  haveI := hprob θ' hθ'
  haveI := hprob θ₀ hθ₀
  haveI := hprob θbar h41.base_mem
  have hE := (E3 ξ hξ P Θ hprob Ŝ hadapt θbar g h41 θ₀ θ' hθ₀ hθ' T hT).2.2
  have hs' := Lmgf_shift ξ hξ P Θ Ŝ hadapt θbar g h41 θ' hθ' T hT ((T : ℝ) • u)
  have hs0 := Lmgf_shift ξ hξ P Θ Ŝ hadapt θbar g h41 θ₀ hθ₀ T hT ((T : ℝ) • (u - η))
  have harg : (T : ℝ) • (u - η) + (T : ℝ) • g θ₀ = (T : ℝ) • u + (T : ℝ) • g θ' := by
    rw [hη, smul_sub, smul_sub]; abel
  rw [harg] at hs0
  have hf' : Lmgf (P θ') (Ŝ T) ((T : ℝ) • u) ≠ ⊤ :=
    (logMGF_ne_top_iff hY _).mp (h42.finite θ' hθ' T hT _)
  have hf0 : Lmgf (P θ₀) (Ŝ T) ((T : ℝ) • (u - η)) ≠ ⊤ :=
    (logMGF_ne_top_iff hY _).mp (h42.finite θ₀ hθ₀ T hT _)
  have hp0 : 0 < (Lmgf (P θ₀) (Ŝ T) ((T : ℝ) • (u - η))).toReal :=
    ENNReal.toReal_pos (Lmgf_pos hY _).ne' hf0
  set a' := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ')).toReal
  set a₀ := (logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ₀)).toReal
  set B := (Lmgf (P θbar) (Ŝ T) ((T : ℝ) • u + (T : ℝ) • g θ')).toReal
  have e' : (Lmgf (P θ') (Ŝ T) ((T : ℝ) • u)).toReal = Real.exp (-a') * B := by
    rw [hs', ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have e0 : (Lmgf (P θ₀) (Ŝ T) ((T : ℝ) • (u - η))).toReal = Real.exp (-a₀) * B := by
    rw [hs0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hrel : (Lmgf (P θ') (Ŝ T) ((T : ℝ) • u)).toReal =
      Real.exp (a₀ - a') * (Lmgf (P θ₀) (Ŝ T) ((T : ℝ) • (u - η))).toReal := by
    rw [e', e0, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hreal : (logMGF (P θ') (Ŝ T) ((T : ℝ) • u)).toReal =
      (logMGF (P θ₀) (Ŝ T) ((T : ℝ) • (u - η))).toReal +
        (logMGF (P θ') (Ŝ T) ((T : ℝ) • η)).toReal := by
    rw [hE, logMGF_toReal hY _ hf', logMGF_toReal hY _ hf0, EReal.toReal_coe, EReal.toReal_coe,
      hrel, Real.log_mul (Real.exp_pos _).ne' hp0.ne', Real.log_exp]
    ring
  show (((T : ℝ)⁻¹ : ℝ) : EReal) * logMGF (P θ₀) (Ŝ T) ((T : ℝ) • (u - η)) +
      (((T : ℝ)⁻¹ * (logMGF (P θ') (Ŝ T) ((T : ℝ) • η)).toReal : ℝ) : EReal) =
    (((T : ℝ)⁻¹ : ℝ) : EReal) * logMGF (P θ') (Ŝ T) ((T : ℝ) • u)
  rw [logMGF_coe_toReal (h42.finite θ₀ hθ₀ T hT ((T : ℝ) • (u - η))),
    logMGF_coe_toReal (h42.finite θ' hθ' T hT ((T : ℝ) • u)),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hreal]
  congr 1
  ring

end ParetoDDO.Aux

theorem ParetoDDO.Aux.lemma41
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ) :
    ∀ θ ∈ Θ, (∀ T, 1 ≤ T → Integrable (Ŝ T) (P θ)) ∧
      Tendsto (fun T => ∫ ω, Ŝ T ω ∂(P θ)) atTop
        (𝓝 (gradient (fun v => (Λ v θ).toReal) 0)) := by
  intro θ hθ
  haveI := hP.isProbabilityMeasure θ hθ
  have hY : ∀ T, 1 ≤ T → Measurable (Ŝ T) := fun T hT =>
    (hS.adapted T hT).mono (histSigma_le hξ T) le_rfl
  refine ⟨fun T hT => integrable_of_fin (hY T hT) (h42.finite θ hθ T hT), ?_⟩
  have hdir := fun (e : Vec d) (ε : ℝ) (hε : 0 < ε) =>
    mean_dir (μ := P θ) Ŝ hY (fun u => Λ u θ) (h42.finite θ hθ) (h42.tendsto θ hθ)
      (h42.ne_bot θ hθ) (h42.zero_mem_interior θ hθ)
      (h42.differentiableAt θ hθ 0 (h42.zero_mem_interior θ hθ)) e ε hε
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcpos : 0 < ε / ((d : ℝ) + 1) := by positivity
  have h1 : ∀ᶠ T : ℕ in atTop, ∀ i : Fin d,
      ⟪EuclideanSpace.single i (1 : ℝ), (∫ ω, Ŝ T ω ∂(P θ)) -
        gradient (fun v => (Λ v θ).toReal) 0⟫ < ε / ((d : ℝ) + 1) :=
    eventually_all.mpr fun i => hdir _ _ hcpos
  have h2 : ∀ᶠ T : ℕ in atTop, ∀ i : Fin d,
      ⟪-EuclideanSpace.single i (1 : ℝ), (∫ ω, Ŝ T ω ∂(P θ)) -
        gradient (fun v => (Λ v θ).toReal) 0⟫ < ε / ((d : ℝ) + 1) :=
    eventually_all.mpr fun i => hdir _ _ hcpos
  filter_upwards [h1, h2] with T hT1 hT2
  rw [dist_eq_norm]
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨i, hi⟩ := exists_coord_ge _ ε hε hcon
  have ha := hT1 i
  have hb := hT2 i
  have h3 : ∀ x : Vec d, ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
    intro x; simp [EuclideanSpace.inner_single_left]
  rw [inner_neg_left, h3] at hb
  rw [h3] at ha
  rcases le_abs.mp hi with h | h <;> linarith


namespace ParetoDDO.Aux

variable {Ω : Type*} {d : ℕ}

/-- Change of measure for Bochner integrals of functions measurable with respect to a
sub-σ-algebra. -/
lemma bochner_change {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {μ ν : @Measure Ω m0}
    {φ : Ω → ℝ} (hφ : Measurable[m] φ) (hφ0 : ∀ ω, 0 ≤ φ ω)
    (h : ∀ A, MeasurableSet[m] A → μ A = ∫⁻ ω in A, ENNReal.ofReal (φ ω) ∂ν)
    {Y : Ω → Vec d} (hY : Measurable[m] Y) (hint : Integrable Y μ) :
    Integrable (fun ω => φ ω • Y ω) ν ∧ ∫ ω, φ ω • Y ω ∂ν = ∫ ω, Y ω ∂μ := by
  have hw : Measurable[m] (fun ω => ENNReal.ofReal (φ ω)) := hφ.ennreal_ofReal
  have htrim : μ.trim hm = (ν.trim hm).withDensity (fun ω => ENNReal.ofReal (φ ω)) := by
    refine @Measure.ext Ω m _ _ (fun A hA => ?_)
    rw [trim_measurableSet_eq hm hA, withDensity_apply _ hA, restrict_trim hm _ hA,
      lintegral_trim hm hw, h A hA]
  have hYs : StronglyMeasurable[m] Y := hY.stronglyMeasurable
  have hsm : StronglyMeasurable[m] (fun ω => φ ω • Y ω) := (hφ.smul hY).stronglyMeasurable
  have hlt : ∀ᵐ ω ∂(ν.trim hm), ENNReal.ofReal (φ ω) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have e1 : ∀ ω, (ENNReal.ofReal (φ ω)).toReal • Y ω = φ ω • Y ω := fun ω => by
    rw [ENNReal.toReal_ofReal (hφ0 ω)]
  constructor
  · have h1 : Integrable Y (μ.trim hm) := hint.trim hm hYs
    rw [htrim] at h1
    have h2 := (integrable_withDensity_iff_integrable_smul' (μ := ν.trim hm) hw hlt).mp h1
    simp only [e1] at h2
    exact integrable_of_integrable_trim hm h2
  · have i1 := integral_trim (μ := ν) hm hsm
    have i2 := integral_trim (μ := μ) hm hYs
    have i3 := @integral_withDensity_eq_integral_toReal_smul Ω (Vec d) m (ν.trim hm) _ _ _ hw hlt Y
    simp only [e1] at i3
    rw [i1, i2, htrim, i3]

end ParetoDDO.Aux

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ θ' : Vec d) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    g θ' - g θ ∈ interior {u : Vec d | Λ u θ ≠ ⊤} ∧
      (∀ T : ℕ, 1 ≤ T → Integrable (fun ω => Real.exp (⟪g θ' - g θ, (T : ℝ) • Ŝ T ω⟫ -
        (logMGF (P θ) (Ŝ T) ((T : ℝ) • (g θ' - g θ))).toReal) • Ŝ T ω) (P θ)) ∧
      Tendsto (fun T : ℕ => ∫ ω, Real.exp (⟪g θ' - g θ, (T : ℝ) • Ŝ T ω⟫ -
          (logMGF (P θ) (Ŝ T) ((T : ℝ) • (g θ' - g θ))).toReal) • Ŝ T ω ∂(P θ)) atTop
        (𝓝 (gradient (fun v => (Λ v θ).toReal) (g θ' - g θ))) := by
  obtain ⟨ℓ, hℓ, -⟩ := tilt_finite ξ hξ P Θ hP.isProbabilityMeasure Ŝ hS.adapted θbar g h41
    Λ h42 θ' θ hθ' hθ
  have hshift := fun u => Lambda_shift ξ hξ P Θ hP.isProbabilityMeasure Ŝ hS.adapted θbar g h41
    Λ h42 θ' θ hθ' hθ u
  set η := g θ' - g θ with hη
  have h0 := h42.zero_mem_interior θ' hθ'
  have hcont : Continuous (fun u : Vec d => u - η) := by fun_prop
  -- domain shift
  have hdom : ∀ u : Vec d, Λ (u - η) θ' ≠ ⊤ → Λ u θ ≠ ⊤ := by
    intro u hu
    rw [hshift u, hℓ, ← EReal.coe_toReal hu (h42.ne_bot θ' hθ' _), ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hmem : η ∈ (fun u : Vec d => u - η) ⁻¹' interior {v : Vec d | Λ v θ' ≠ ⊤} := by
    show η - η ∈ interior {v : Vec d | Λ v θ' ≠ ⊤}
    rw [sub_self]; exact h0
  have hopen : IsOpen ((fun u : Vec d => u - η) ⁻¹' interior {v : Vec d | Λ v θ' ≠ ⊤}) :=
    isOpen_interior.preimage hcont
  have hsubset : (fun u : Vec d => u - η) ⁻¹' interior {v : Vec d | Λ v θ' ≠ ⊤} ⊆
      {u : Vec d | Λ u θ ≠ ⊤} := fun u hu => hdom u (interior_subset hu)
  have hint : η ∈ interior {u : Vec d | Λ u θ ≠ ⊤} :=
    interior_maximal hsubset hopen hmem
  -- gradient identity
  set F : Vec d → ℝ := fun v => (Λ v θ').toReal with hF
  have hgradF : HasGradientAt F (gradient F 0) 0 :=
    (h42.differentiableAt θ' hθ' 0 h0).hasGradientAt
  have hgrad_eq : gradient (fun v => (Λ v θ).toReal) η = gradient F 0 := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun u : Vec d => u - η) (ContinuousLinearMap.id ℝ (Vec d)) η :=
      (hasFDerivAt_id η).sub_const η
    have hF' : HasFDerivAt F ((InnerProductSpace.toDual ℝ (Vec d)) (gradient F 0)) (η - η) := by
      rw [sub_self]; exact hgradF.hasFDerivAt
    have hK := (HasFDerivAt.comp (g := F) (f := fun u : Vec d => u - η) η hF' hsub).add_const ℓ
    rw [ContinuousLinearMap.comp_id] at hK
    refine hK.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with u hu
    have hu' : Λ (u - η) θ' ≠ ⊤ := interior_subset hu
    show (Λ u θ).toReal = F (u - η) + ℓ
    rw [hshift u, hℓ, ← EReal.coe_toReal hu' (h42.ne_bot θ' hθ' _), ← EReal.coe_add,
      EReal.toReal_coe]
  -- change of measure
  have hY : ∀ T, 1 ≤ T → Measurable (Ŝ T) := fun T hT =>
    (hS.adapted T hT).mono (histSigma_le hξ T) le_rfl
  have hcm : ∀ T : ℕ, 1 ≤ T →
      Integrable (fun ω => Real.exp (⟪η, (T : ℝ) • Ŝ T ω⟫ -
        (logMGF (P θ) (Ŝ T) ((T : ℝ) • η)).toReal) • Ŝ T ω) (P θ) ∧
      ∫ ω, Real.exp (⟪η, (T : ℝ) • Ŝ T ω⟫ -
        (logMGF (P θ) (Ŝ T) ((T : ℝ) • η)).toReal) • Ŝ T ω ∂(P θ) = ∫ ω, Ŝ T ω ∂(P θ') := by
    intro T hT
    haveI := hP.isProbabilityMeasure θ' hθ'
    have hYm := hS.adapted T hT
    have hden := (E3 ξ hξ P Θ hP.isProbabilityMeasure Ŝ hS.adapted θbar g h41 θ' θ hθ' hθ T
      hT).2.1
    have hφ : Measurable[histSigma ξ T] (fun ω => Real.exp (⟪η, (T : ℝ) • Ŝ T ω⟫ -
        (logMGF (P θ) (Ŝ T) ((T : ℝ) • η)).toReal)) :=
      Real.measurable_exp.comp
        ((measurable_const.inner (hYm.const_smul (T : ℝ))).sub_const _)
    exact bochner_change (histSigma_le hξ T) hφ (fun ω => (Real.exp_pos _).le) hden hYm
      (integrable_of_fin (hY T hT) (h42.finite θ' hθ' T hT))
  refine ⟨hint, fun T hT => (hcm T hT).1, ?_⟩
  rw [hgrad_eq]
  have hlim := (lemma41 ξ hξ P Θ hP Ŝ S Sinf hS Λ h42 θ' hθ').2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (hcm T hT).2.symm
