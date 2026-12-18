-- Prove2me | solution 1 for PrettyGoodShadow.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:30:04.997873+00:00
-- url     : https://prove2.me/submissions/de5b1fa3-fd6a-4d07-baf2-30b8cc4deea7

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_53.hex_cf.Def_PrettyGoodShadow_Delta
import Theorems.hex_dc.hex_e2.Thm_RobustOpt2009_RobustMDP_RobustDP_finite_pinsker

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Matrix
open scoped ComplexOrder MatrixOrder
open PrettyGoodShadow
open ShadowTomography.UpperBound (tensorPow)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)

namespace P47

theorem aeval_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (q : Polynomial ℝ) :
    Polynomial.aeval (diagonal d) q = diagonal (fun i => Polynomial.aeval (d i) q) := by
  have h1 : Polynomial.aeval (diagonal d) q = diagonalAlgHom ℝ (Polynomial.aeval d q) := by
    rw [← Polynomial.aeval_algHom_apply]; rfl
  rw [h1]
  show diagonal (Polynomial.aeval d q) = _
  congr 1
  funext i
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ι => ℂ) i) d q
  simpa using this.symm

theorem spectrum_diag_subset {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    spectrum ℝ (diagonal (fun i => (d i : ℂ))) ⊆ Set.range d := by
  intro r hr
  rw [spectrum.mem_iff] at hr
  by_contra hcon
  apply hr
  have e : algebraMap ℝ (Matrix ι ι ℂ) r - diagonal (fun i => (d i : ℂ)) =
      diagonal (fun i => ((r - d i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h, Matrix.one_apply_ne h]
  rw [e, isUnit_diagonal, Pi.isUnit_iff]
  intro i
  apply Ne.isUnit
  intro h
  apply hcon
  refine ⟨i, ?_⟩
  have := congrArg Complex.re h
  simp at this
  linarith

theorem cfc_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (f (d i) : ℂ)) := by
  classical
  set s : Finset ℝ := Finset.univ.image d
  set q : Polynomial ℝ := Lagrange.interpolate s id f
  have hq : ∀ i, q.eval (d i) = f (d i) := by
    intro i
    exact Lagrange.eval_interpolate_at_node (s := s) (v := id) f (Set.injOn_id _)
      (Finset.mem_image_of_mem d (Finset.mem_univ i))
  have hcongr : Set.EqOn f (fun x => q.eval x) (spectrum ℝ (diagonal (fun i => (d i : ℂ)))) := by
    intro r hr
    obtain ⟨i, rfl⟩ := spectrum_diag_subset d hr
    exact (hq i).symm
  have hsa : IsSelfAdjoint (diagonal (fun i => (d i : ℂ))) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1; funext i; simp
  rw [cfc_congr hcongr, cfc_polynomial q _ hsa, aeval_diag]
  congr 1
  funext i
  rw [← hq i]
  rw [show (d i : ℂ) = algebraMap ℝ ℂ (d i) from rfl, Polynomial.aeval_algebraMap_apply]
  simp

section Diag
variable {V : Type} [Fintype V] [DecidableEq V]

theorem relEnt_diag (pv mv : V → ℝ) (hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ)))) :
    relativeEntropy (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ))) =
      ((∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) : ℝ) : EReal) := by
  unfold relativeEntropy
  rw [if_pos hsupp, cfc_diag, cfc_diag, diagonal_mul_diagonal, diagonal_sub, trace_diagonal]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp

theorem supp_diag (pv mv : V → ℝ) (hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ)))) :
    ∀ v, mv v = 0 → pv v = 0 := by
  intro v hv
  have hk : (Pi.single v (1 : ℂ)) ∈ LinearMap.ker (diagonal (fun v => (mv v : ℂ))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext w
    rw [mulVec_diagonal]
    by_cases h : w = v
    · subst h; simp [hv]
    · simp [h]
  have := hsupp hk
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  have h2 := congrFun this v
  rw [mulVec_diagonal] at h2
  simp at h2
  exact h2

/-- Pinsker's inequality for an event, from the finite Pinsker inequality on the support. -/
theorem pinsker_event (pv mv : V → ℝ) (hp0 : ∀ v, 0 ≤ pv v) (hm0 : ∀ v, 0 ≤ mv v)
    (hp1 : ∑ v, pv v = 1) (hm1 : ∑ v, mv v = 1) (hsupp : ∀ v, mv v = 0 → pv v = 0)
    (T : Finset V) :
    ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤
      Real.sqrt ((1 / 2) * ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v))) := by
  classical
  set S := Finset.univ.filter (fun v => mv v ≠ 0) with hS
  set n := S.card
  let e : Fin n ≃ S := S.equivFin.symm
  set p' : Fin n → ℝ := fun j => pv (e j)
  set q' : Fin n → ℝ := fun j => mv (e j)
  have hsumS : ∀ g : V → ℝ, (∀ v, mv v = 0 → g v = 0) → ∑ j, g (e j) = ∑ v, g v := by
    intro g hg
    rw [show ∑ j, g (e j) = ∑ v : S, g v from Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Finset.sum_coe_sort S g]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h
    · rfl
    · push_neg at h; exact (hg v h).symm
  have hq'pos : ∀ j, 0 < q' j := by
    intro j
    have hj : mv (e j) ≠ 0 := (Finset.mem_filter.mp (e j).2).2
    exact lt_of_le_of_ne (hm0 _) (Ne.symm hj)
  have hp'simp : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => hp0 _, ?_⟩
    rw [hsumS pv hsupp, hp1]
  have hq'simp : q' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => hm0 _, ?_⟩
    rw [hsumS mv (fun v h => h), hm1]
  have hpin := RobustOpt2009.RobustMDP.RobustDP.finite_pinsker p' q' hp'simp hq'simp hq'pos
  have hL1 : ∑ j, |p' j - q' j| = ∑ v, |pv v - mv v| :=
    hsumS (fun v => |pv v - mv v|) (fun v h => by simp [h, hsupp v h])
  have hKL : ∑ j, p' j * Real.log (p' j / q' j) =
      ∑ v, (pv v * Real.log (pv v) - pv v * Real.log (mv v)) := by
    have : ∀ j, p' j * Real.log (p' j / q' j) =
        pv (e j) * Real.log (pv (e j)) - pv (e j) * Real.log (mv (e j)) := by
      intro j
      by_cases hp : pv (e j) = 0
      · simp [p', hp]
      · simp only [p', q']
        rw [Real.log_div hp (hq'pos j).ne', mul_sub]
    simp_rw [this]
    exact hsumS (fun v => pv v * Real.log (pv v) - pv v * Real.log (mv v))
      (fun v h => by simp [h, hsupp v h])
  rw [hL1, hKL] at hpin
  -- event bound by half the L1 distance
  have hev : ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤ (1 / 2) * ∑ v, |pv v - mv v| := by
    have h1 : ∑ v ∈ T, pv v - ∑ v ∈ T, mv v ≤ ∑ v, max (pv v - mv v) 0 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ v ∈ T, (pv v - mv v) ≤ ∑ v ∈ T, max (pv v - mv v) 0 :=
            Finset.sum_le_sum (fun v _ => le_max_left _ _)
        _ ≤ ∑ v, max (pv v - mv v) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun v _ _ => le_max_right _ _)
    have h2 : ∑ v, max (pv v - mv v) 0 = (1 / 2) * ∑ v, |pv v - mv v| := by
      have hzero : ∑ v, (pv v - mv v) = 0 := by rw [Finset.sum_sub_distrib, hp1, hm1, sub_self]
      have : ∀ v, max (pv v - mv v) 0 = (1 / 2) * (|pv v - mv v| + (pv v - mv v)) := by
        intro v
        rcases le_or_gt 0 (pv v - mv v) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h.le, abs_of_neg h]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hzero, add_zero]
    linarith
  have hnn : 0 ≤ (1 / 2) * ∑ v, |pv v - mv v| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun v _ => abs_nonneg _))
  refine hev.trans ?_
  apply Real.le_sqrt_of_sq_le
  nlinarith [hpin]

end Diag

section Hoeff
open MeasureTheory ProbabilityTheory
theorem bernoulli_hoeffding (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℝ) (ht : 0 < t) :
    θ * Real.exp (t * (1 - θ)) + (1 - θ) * Real.exp (-(t * θ)) ≤ Real.exp (t ^ 2 / 8) := by
  let μ : Measure Bool := ENNReal.ofReal (1 - θ) • Measure.dirac false +
    ENNReal.ofReal θ • Measure.dirac true
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0]
    simp
  let X : Bool → ℝ := fun b => (if b then 1 else 0) - θ
  have hm : AEMeasurable X μ := (measurable_of_countable X).aemeasurable
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-θ) (1 - θ) := by
    refine ae_of_all _ (fun ω => ?_)
    cases ω <;> simp [X] <;> constructor <;> linarith
  have hint : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (1 - θ) * f false + θ * f true := by
    intro f
    have hi1 : Integrable f (ENNReal.ofReal (1 - θ) • Measure.dirac false) :=
      (Integrable.of_finite (μ := Measure.dirac false)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable f (ENNReal.ofReal θ • Measure.dirac true) :=
      (Integrable.of_finite (μ := Measure.dirac true)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - θ), ENNReal.toReal_ofReal h0]
  have hc : ∫ ω, X ω ∂μ = 0 := by
    rw [hint]; simp [X]; ring
  have key := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hm hb hc ht
  have hmgf : mgf X μ t = θ * Real.exp (t * (1 - θ)) + (1 - θ) * Real.exp (-(t * θ)) := by
    unfold mgf
    rw [hint]
    simp [X]
    ring_nf
  rw [hmgf] at key
  have hnorm : ((‖(1 - θ) - -θ‖₊ : NNReal) : ℝ) = 1 := by
    rw [show (1 - θ) - -θ = (1 : ℝ) by ring]
    simp
  rw [hnorm] at key
  calc θ * Real.exp (t * (1 - θ)) + (1 - θ) * Real.exp (-(t * θ))
      ≤ Real.exp ((1 / 2) ^ 2 * t ^ 2 / 2) := key
    _ = Real.exp (t ^ 2 / 8) := by congr 1; ring

/-- Chernoff–Hoeffding upper tail for `k` i.i.d. Bernoulli(`θ`) bits. -/
theorem upper_tail (θ c γ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hγ : 0 < γ) (hθ : θ ≤ c - γ)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) ≤ Real.exp (-2 * k * γ ^ 2) := by
  set l := 4 * γ with hl
  have hl0 : 0 < l := by rw [hl]; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set w : Bool → ℝ := fun b => if b then θ else 1 - θ with hw
  have hw0 : ∀ b, 0 ≤ w b := fun b => by cases b <;> simp [hw] <;> linarith
  set e : Bool → ℝ := fun b => Real.exp (l * ((if b then (1 : ℝ) else 0) - c)) with he
  have hprod_e : ∀ v : Fin k → Bool, ∏ i, e (v i) =
      Real.exp (l * (∑ i, (if v i then (1 : ℝ) else 0) - k * c)) := by
    intro v
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  -- step a
  have ha : ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, w (v i) ≤ ∑ v : Fin k → Bool, ∏ i, (w (v i) * e (v i)) := by
    calc _ ≤ ∑ v ∈ Finset.univ.filter
          (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
          ∏ i, (w (v i) * e (v i)) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          rw [Finset.mem_filter] at hv
          rw [Finset.prod_mul_distrib, hprod_e]
          have hS : (k : ℝ) * c ≤ ∑ i, (if v i then (1 : ℝ) else 0) := by
            have := hv.2
            rw [le_inv_mul_iff₀ hkpos] at this
            linarith
          have h1' : 1 ≤ Real.exp (l * (∑ i, (if v i then (1 : ℝ) else 0) - k * c)) :=
            Real.one_le_exp (mul_nonneg hl0.le (by linarith))
          have hp : 0 ≤ ∏ i, w (v i) := Finset.prod_nonneg (fun i _ => hw0 _)
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ => Finset.prod_nonneg (fun i _ =>
            mul_nonneg (hw0 _) (Real.exp_pos _).le))
  -- step b
  have hb : ∑ v : Fin k → Bool, ∏ i, (w (v i) * e (v i)) =
      (θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c))) ^ k := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) => w b * e b)]
    simp [Fintype.sum_bool, hw, he, add_comm]
  -- step c
  have hc : θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c)) ≤
      Real.exp (-2 * γ ^ 2) := by
    have hfac : θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c)) =
        Real.exp (l * (θ - c)) *
          (θ * Real.exp (l * (1 - θ)) + (1 - θ) * Real.exp (-(l * θ))) := by
      have e1 : Real.exp (l * (1 - c)) = Real.exp (l * (θ - c)) * Real.exp (l * (1 - θ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (l * (0 - c)) = Real.exp (l * (θ - c)) * Real.exp (-(l * θ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2]; ring
    rw [hfac]
    have hH := bernoulli_hoeffding θ h0 h1 l hl0
    calc Real.exp (l * (θ - c)) * (θ * Real.exp (l * (1 - θ)) + (1 - θ) * Real.exp (-(l * θ)))
        ≤ Real.exp (l * (θ - c)) * Real.exp (l ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
      _ = Real.exp (l * (θ - c) + l ^ 2 / 8) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 * γ ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [hl]
          nlinarith
  have hbase0 : 0 ≤ θ * Real.exp (l * (1 - c)) + (1 - θ) * Real.exp (l * (0 - c)) := by
    have := Real.exp_pos (l * (1 - c)); have := Real.exp_pos (l * (0 - c))
    have : 0 ≤ 1 - θ := by linarith
    positivity
  calc _ ≤ ∑ v : Fin k → Bool, ∏ i, (w (v i) * e (v i)) := ha
    _ = _ := hb
    _ ≤ (Real.exp (-2 * γ ^ 2)) ^ k := pow_le_pow_left₀ hbase0 hc k
    _ = Real.exp (-2 * k * γ ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Lower tail, by the symmetry `v ↦ ¬v`. -/
theorem lower_tail (θ c γ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hγ : 0 < γ) (hθ : c + γ ≤ θ)
    (k : ℕ) (hk : 1 ≤ k) :
    1 - ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) ≤ Real.exp (-2 * k * γ ^ 2) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have htot : ∑ v : Fin k → Bool, ∏ i, (if v i then θ else 1 - θ) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) => if b then θ else 1 - θ)]
    simp
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0))
    (fun v => ∏ i, (if v i then θ else 1 - θ))
  rw [htot] at hsplit
  have h1m : 1 - ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) =
      ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => ¬ c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ) := by linarith
  rw [h1m]
  let σ : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun v i => !(v i)
      invFun := fun v i => !(v i)
      left_inv := fun v => by funext i; simp
      right_inv := fun v => by funext i; simp }
  have hmean : ∀ v : Fin k → Bool, (k : ℝ)⁻¹ * ∑ i, (if σ v i then (1 : ℝ) else 0) =
      1 - (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0) := by
    intro v
    have : ∀ i, (if σ v i then (1 : ℝ) else 0) = 1 - (if v i then (1 : ℝ) else 0) := by
      intro i; simp only [σ, Equiv.coe_fn_mk]; by_cases h : v i = true <;> simp [h]
    simp_rw [this]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hw : ∀ v : Fin k → Bool, ∏ i, (if σ v i then 1 - θ else 1 - (1 - θ)) =
      ∏ i, (if v i then θ else 1 - θ) := by
    intro v
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [σ, Equiv.coe_fn_mk]; by_cases h : v i = true <;> simp [h]
  calc ∑ v ∈ Finset.univ.filter
        (fun v : Fin k → Bool => ¬ c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)),
      ∏ i, (if v i then θ else 1 - θ)
      ≤ ∑ v : Fin k → Bool, if 1 - c ≤ (k : ℝ)⁻¹ * ∑ i, (if σ v i then (1 : ℝ) else 0) then
          ∏ i, (if σ v i then 1 - θ else 1 - (1 - θ)) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum (fun v _ => ?_)
        rw [hmean, hw]
        have hnn : 0 ≤ ∏ i, (if v i then θ else 1 - θ) :=
          Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith)
        by_cases ha : c ≤ (k : ℝ)⁻¹ * ∑ i, (if v i then (1 : ℝ) else 0)
        · rw [if_neg (not_not.mpr ha)]
          split_ifs
          · exact hnn
          · exact le_rfl
        · rw [if_pos ha, if_pos (by linarith [not_le.mp ha])]
    _ = ∑ u : Fin k → Bool, if 1 - c ≤ (k : ℝ)⁻¹ * ∑ i, (if u i then (1 : ℝ) else 0) then
          ∏ i, (if u i then 1 - θ else 1 - (1 - θ)) else 0 :=
        Fintype.sum_equiv σ _ _ (fun v => rfl)
    _ = ∑ u ∈ Finset.univ.filter
          (fun u : Fin k → Bool => 1 - c ≤ (k : ℝ)⁻¹ * ∑ i, (if u i then (1 : ℝ) else 0)),
          ∏ i, (if u i then 1 - θ else 1 - (1 - θ)) := by rw [Finset.sum_filter]
    _ ≤ Real.exp (-2 * k * γ ^ 2) :=
        upper_tail (1 - θ) (1 - c) γ (by linarith) (by linarith) hγ (by linarith) k hk

end Hoeff

section Bern
variable {k : ℕ}

/-- The Bernoulli weights on `Fin 2` (`1` = success). -/
def bw (θ : ℝ) (j : Fin 2) : ℝ := if j = 1 then θ else 1 - θ

def pw (θ : ℝ) (v : Fin k → Fin 2) : ℝ := ∏ i, bw θ (v i)

noncomputable def mean (v : Fin k → Fin 2) : ℝ := (k : ℝ)⁻¹ * ∑ i, (if v i = 1 then (1 : ℝ) else 0)

theorem bern_eq (θ : ℝ) : bern θ = diagonal (fun j => ((bw θ j : ℝ) : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bern, bw]

theorem tensorPow_diagonal {D : Type} [Fintype D] [DecidableEq D] (g : D → ℝ) (n : ℕ) :
    tensorPow (diagonal (fun j => ((g j : ℝ) : ℂ))) n =
      diagonal (fun v : Fin n → D => ((∏ i, g (v i) : ℝ) : ℂ)) := by
  ext x y
  simp only [tensorPow, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push_neg at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem pw_nonneg (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (v : Fin k → Fin 2) : 0 ≤ pw θ v :=
  Finset.prod_nonneg (fun i _ => by unfold bw; split_ifs <;> linarith)

theorem sum_pw (θ : ℝ) : ∑ v : Fin k → Fin 2, pw θ v = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin 2) => bw θ j)]
  simp [bw, Fin.sum_univ_two]

/-- Transfer to the `Bool`-indexed tail bounds. -/
def σB : (Fin k → Fin 2) ≃ (Fin k → Bool) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv

theorem fte0 : finTwoEquiv (0 : Fin 2) = false := rfl
theorem fte1 : finTwoEquiv (1 : Fin 2) = true := rfl

theorem bw_eq (θ : ℝ) (j : Fin 2) : bw θ j = if finTwoEquiv j then θ else 1 - θ := by
  fin_cases j <;> simp [bw, fte0, fte1]

theorem ind_eq (j : Fin 2) : (if j = 1 then (1 : ℝ) else 0) = if finTwoEquiv j then (1 : ℝ) else 0 := by
  fin_cases j <;> simp [fte0, fte1]

theorem upper_tail2 (θ c γ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hγ : 0 < γ) (hθ : θ ≤ c - γ)
    (hk : 1 ≤ k) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 2 => c ≤ mean v), pw θ v ≤
      Real.exp (-2 * k * γ ^ 2) := by
  have := upper_tail θ c γ h0 h1 hγ hθ k hk
  refine le_of_eq_of_le ?_ this
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv σB _ _ (fun v => ?_)
  simp only [σB, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, mean, pw]
  simp_rw [bw_eq, ind_eq]
  rfl

theorem lower_tail2 (θ c γ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hγ : 0 < γ) (hθ : c + γ ≤ θ)
    (hk : 1 ≤ k) :
    1 - ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 2 => c ≤ mean v), pw θ v ≤
      Real.exp (-2 * k * γ ^ 2) := by
  have := lower_tail θ c γ h0 h1 hγ hθ k hk
  refine le_of_eq_of_le ?_ this
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv σB _ _ (fun v => ?_)
  simp only [σB, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, mean, pw]
  simp_rw [bw_eq, ind_eq]
  rfl

end Bern

theorem trace_mul_psd_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (M P : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem obs_mem {d : Type} [Fintype d] [DecidableEq d] (A ρ : Matrix d d ℂ) (hA : QAlgorithms.IsEffect A)
    (hρ : WildeQIT.IsDensityOperator ρ) : 0 ≤ obs A ρ ∧ obs A ρ ≤ 1 := by
  unfold obs
  have h1 := Complex.nonneg_iff.mp (trace_mul_psd_nonneg A ρ hA.1 hρ.1)
  have h2 := Complex.nonneg_iff.mp (trace_mul_psd_nonneg (1 - A) ρ hA.2 hρ.1)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2] at h2
  simp only [Complex.sub_re, Complex.one_re] at h2
  exact ⟨h1.1, by linarith [h2.1]⟩

end P47

open P47 in
theorem solution {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (A : Matrix d d ℂ) (hA : QAlgorithms.IsEffect A)
    (lam : L → ℝ) (hlam0 : ∀ y, 0 ≤ lam y) (hlam1 : ∑ y, lam y = 1) (x : L) (ε : ℝ) (hε : 0 < ε)
    (k : ℕ) (hk : 1 ≤ k)
    (hD : relativeEntropy (tensorPow (bern (obs A (ρ x))) k) (bernMix A ρ lam k) ≠ ⊤) :
    ∑ y with ε < |obs A (ρ y) - obs A (ρ x)|, lam y ≤
      4 * Real.exp (-((k : ℝ) * ε ^ 2) / 2) +
        Real.sqrt ((1 / 2) *
          (relativeEntropy (tensorPow (bern (obs A (ρ x))) k) (bernMix A ρ lam k)).toReal) := by
  classical
  set θ : L → ℝ := fun y => obs A (ρ y) with hθdef
  have hθ : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => obs_mem A (ρ y) hA (hρ y)
  set pv : (Fin k → Fin 2) → ℝ := pw (θ x) with hpv
  set mv : (Fin k → Fin 2) → ℝ := fun v => ∑ y, lam y * pw (θ y) v with hmv
  have hP : tensorPow (bern (obs A (ρ x))) k = diagonal (fun v => (pv v : ℂ)) := by
    rw [bern_eq, tensorPow_diagonal]; rfl
  have hM : bernMix A ρ lam k = diagonal (fun v => (mv v : ℂ)) := by
    unfold bernMix
    simp_rw [bern_eq, tensorPow_diagonal]
    ext v w
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    by_cases h : v = w
    · subst h
      simp only [if_true, hmv]
      push_cast
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp [pw, Complex.ofReal_prod, hθdef]
    · simp [h]
  rw [hP, hM] at hD ⊢
  have hsupp : QAlgorithms.Papers.Independent.Dependency50.P21.IsSupported
      (diagonal (fun v => (pv v : ℂ))) (diagonal (fun v => (mv v : ℂ))) := by
    by_contra hcon
    apply hD
    unfold relativeEntropy
    rw [if_neg hcon]
  rw [relEnt_diag pv mv hsupp, EReal.toReal_coe]
  have hsupp' := supp_diag pv mv hsupp
  have hp0 : ∀ v, 0 ≤ pv v := fun v => pw_nonneg _ (hθ x).1 (hθ x).2 v
  have hm0 : ∀ v, 0 ≤ mv v := fun v =>
    Finset.sum_nonneg (fun y _ => mul_nonneg (hlam0 y) (pw_nonneg _ (hθ y).1 (hθ y).2 v))
  have hp1 : ∑ v, pv v = 1 := sum_pw _
  have hm1 : ∑ v, mv v = 1 := by
    simp only [hmv]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_pw, mul_one, hlam1]
  set T := Finset.univ.filter (fun v : Fin k → Fin 2 => |mean v - θ x| ≤ ε / 2) with hT
  have hpin := pinsker_event pv mv hp0 hm0 hp1 hm1 hsupp' T
  set e := Real.exp (-2 * k * (ε / 2) ^ 2) with he
  have he' : e = Real.exp (-((k : ℝ) * ε ^ 2) / 2) := by rw [he]; congr 1; ring
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hε2 : 0 < ε / 2 := by linarith
  -- (a) the true law puts mass at least `1 - 2e` on `T`
  have hPT : 1 - 2 * e ≤ ∑ v ∈ T, pv v := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin k → Fin 2 => |mean v - θ x| ≤ ε / 2) pv
    rw [hp1] at hsplit
    have hup : ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 2 => θ x + ε / 2 ≤ mean v), pv v ≤ e :=
      upper_tail2 (θ x) (θ x + ε / 2) (ε / 2) (hθ x).1 (hθ x).2 hε2 (by linarith) hk
    have hlo : 1 - ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 2 => θ x - ε / 2 ≤ mean v), pv v ≤ e :=
      lower_tail2 (θ x) (θ x - ε / 2) (ε / 2) (hθ x).1 (hθ x).2 hε2 (by linarith) hk
    have hlo' := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin k → Fin 2 => θ x - ε / 2 ≤ mean v) pv
    rw [hp1] at hlo'
    have hcomp : ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 2 => ¬ |mean v - θ x| ≤ ε / 2), pv v ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 2 => θ x + ε / 2 ≤ mean v), pv v +
        ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin 2 => ¬ θ x - ε / 2 ≤ mean v), pv v := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun v _ => ?_)
      have hv := hp0 v
      by_cases h1 : |mean v - θ x| ≤ ε / 2
      · rw [if_neg (not_not.mpr h1)]
        split_ifs <;> linarith
      · rw [if_pos h1]
        have hcase : θ x + ε / 2 ≤ mean v ∨ mean v < θ x - ε / 2 := by
          rcases lt_abs.mp (not_le.mp h1) with h | h
          · left; linarith
          · right; linarith
        rcases hcase with h | h
        · rw [if_pos h]; split_ifs <;> linarith
        · rw [if_pos (not_le.mpr h)]; split_ifs <;> linarith
    linarith
  -- (b) the mixture puts mass at most `1 - S + e` on `T`
  set S := ∑ y with ε < |obs A (ρ y) - obs A (ρ x)|, lam y with hS
  have hQ1 : ∀ y, ∑ v ∈ T, pw (θ y) v ≤ 1 := by
    intro y
    rw [← sum_pw (k := k) (θ y)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => pw_nonneg _ (hθ y).1 (hθ y).2 v)
  have hQfar : ∀ y, ε < |θ y - θ x| → ∑ v ∈ T, pw (θ y) v ≤ e := by
    intro y hy
    rcases lt_abs.mp hy with hy | hy
    · -- θ y > θ x + ε
      have hlo := lower_tail2 (θ y) (θ y - ε / 2) (ε / 2) (hθ y).1 (hθ y).2 hε2 (by linarith) hk
      have hlo' := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : Fin k → Fin 2 => θ y - ε / 2 ≤ mean v) (pw (θ y))
      rw [sum_pw] at hlo'
      have hsub : T ⊆ Finset.univ.filter (fun v : Fin k → Fin 2 => ¬ θ y - ε / 2 ≤ mean v) := by
        intro v hv
        rw [hT, Finset.mem_filter] at hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := (abs_le.mp hv.2).2
        push_neg; linarith
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => pw_nonneg _ (hθ y).1 (hθ y).2 v)
      linarith
    · -- θ y < θ x - ε
      have hup := upper_tail2 (θ y) (θ y + ε / 2) (ε / 2) (hθ y).1 (hθ y).2 hε2 (by linarith) hk
      have hsub : T ⊆ Finset.univ.filter (fun v : Fin k → Fin 2 => θ y + ε / 2 ≤ mean v) := by
        intro v hv
        rw [hT, Finset.mem_filter] at hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := (abs_le.mp hv.2).1
        linarith
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => pw_nonneg _ (hθ y).1 (hθ y).2 v)
      linarith
  have hMT : ∑ v ∈ T, mv v ≤ 1 - S + e := by
    have hswap : ∑ v ∈ T, mv v = ∑ y, lam y * ∑ v ∈ T, pw (θ y) v := by
      simp only [hmv]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    rw [hswap]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => ε < |obs A (ρ y) - obs A (ρ x)|) (fun y => lam y * ∑ v ∈ T, pw (θ y) v)
    have hsplitl := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => ε < |obs A (ρ y) - obs A (ρ x)|) lam
    rw [hlam1] at hsplitl
    have hfar : ∑ y ∈ Finset.univ.filter (fun y => ε < |obs A (ρ y) - obs A (ρ x)|),
        lam y * ∑ v ∈ T, pw (θ y) v ≤ S * e := by
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum (fun y hy => ?_)
      rw [Finset.mem_filter] at hy
      exact mul_le_mul_of_nonneg_left (hQfar y hy.2) (hlam0 y)
    have hnear : ∑ y ∈ Finset.univ.filter (fun y => ¬ ε < |obs A (ρ y) - obs A (ρ x)|),
        lam y * ∑ v ∈ T, pw (θ y) v ≤
        ∑ y ∈ Finset.univ.filter (fun y => ¬ ε < |obs A (ρ y) - obs A (ρ x)|), lam y := by
      refine Finset.sum_le_sum (fun y _ => ?_)
      calc lam y * ∑ v ∈ T, pw (θ y) v ≤ lam y * 1 := mul_le_mul_of_nonneg_left (hQ1 y) (hlam0 y)
        _ = lam y := mul_one _
    have hS1 : S ≤ 1 := by
      rw [← hlam1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun y _ _ => hlam0 y)
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun y _ => hlam0 y)
    have : S * e ≤ e := by nlinarith
    linarith
  rw [← he']
  linarith
