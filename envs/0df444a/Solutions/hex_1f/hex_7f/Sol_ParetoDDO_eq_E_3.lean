-- Prove2me | solution 1 for ParetoDDO.eq_E_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:12:39.713668+00:00
-- url     : https://prove2.me/submissions/4875b97d-eb4b-4efd-b0a4-a7bd98d2a4ee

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
      ∀ A : Set Ω, MeasurableSet[histSigma ξ T] A →
        P θ A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (⟪g θ - g θ', (T : ℝ) • Ŝ T ω⟫ -
          (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal)) ∂(P θ') := by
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
  refine ⟨(logMGF_ne_top_iff hY _).mpr hfin, fun A hA => ?_⟩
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

end ParetoDDO.Aux

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (θ θ' : Vec d) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (T : ℕ) (hT : 1 ≤ T) :
    logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ')) ≠ ⊤ ∧
      ∀ A : Set Ω, MeasurableSet[histSigma ξ T] A →
        P θ A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (⟪g θ - g θ', (T : ℝ) • Ŝ T ω⟫ -
          (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal)) ∂(P θ') :=
  E3 ξ hξ P Θ hP.isProbabilityMeasure Ŝ hS.adapted θbar g h41 θ θ' hθ hθ' T hT
