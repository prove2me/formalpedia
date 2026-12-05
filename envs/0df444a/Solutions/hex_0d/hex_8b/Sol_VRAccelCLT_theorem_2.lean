-- Prove2me | solution 1 for VRAccelCLT.theorem_2
-- status  : ACCEPTED   (disprove)
-- author  : @fl-39
-- created : 2026-12-05T16:22:53.681949+00:00
-- url     : https://prove2.me/submissions/d23f1b21-ac7f-41b2-b8b9-cfee2d6494d0

import Mathlib
import Definitions.hex_66.hex_6e.Def_VRAccelCLT_specRad
import Definitions.hex_a8.hex_6c.Def_VRAccelCLT_batchSize
import Definitions.hex_20.hex_3b.Def_VRAccelCLT_SmoothStronglyConvex
import Definitions.hex_a1.hex_50.Def_VRAccelCLT_IsVRNoise
import Definitions.hex_2a.hex_9e.Def_VRAccelCLT_Assumption2i
import Definitions.hex_9f.hex_34.Def_VRAccelCLT_Assumption2ii
import Definitions.hex_72.hex_8a.Def_VRAccelCLT_IsAlg2Run
import Definitions.hex_ab.hex_56.Def_VRAccelCLT_P2
import Definitions.hex_b5.hex_83.Def_VRAccelCLT_Sigma2
import Definitions.hex_26.hex_93.Def_VRAccelCLT_stack

open MeasureTheory ProbabilityTheory Filter Complex VRAccelCLT
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

section Counterexample

private instance : MeasurableSpace (ULift.{0} Bool) := ⊤

private noncomputable def coinMeasure : Measure (ULift.{0} Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨true⟩ + (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨false⟩

private instance : IsProbabilityMeasure (coinMeasure) := by
  constructor
  simp only [coinMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

private noncomputable def radSpace : Measure (ℕ → ULift.{0} Bool) :=
  Measure.infinitePi (fun _ : ℕ => coinMeasure)

private instance : IsProbabilityMeasure (radSpace) := by
  unfold radSpace
  infer_instance

private def rad (b : ULift.{0} Bool) : ℝ := if b.down then 1 else -1

private lemma rad_sq (b : ULift.{0} Bool) : rad b ^ 2 = 1 := by
  cases b with | up b => cases b <;> norm_num [rad]

private lemma integral_rad_coin : ∫ b, rad b ∂coinMeasure = 0 := by
  have hint_t : Integrable rad ((1 / 2 : ℝ≥0∞) • Measure.dirac (⟨true⟩ : ULift.{0} Bool)) := by
    refine Integrable.smul_measure ?_ (by simp)
    exact integrable_dirac (by simp)
  have hint_f : Integrable rad ((1 / 2 : ℝ≥0∞) • Measure.dirac (⟨false⟩ : ULift.{0} Bool)) := by
    refine Integrable.smul_measure ?_ (by simp)
    exact integrable_dirac (by simp)
  rw [coinMeasure, integral_add_measure hint_t hint_f, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [rad, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

private lemma integral_cexp_rad_pi_coin :
    ∫ b, Complex.exp (((-rad b * Real.pi : ℝ) : ℂ) * I) ∂coinMeasure = -1 := by
  let g : ULift.{0} Bool → ℂ := fun b => Complex.exp (((-rad b * Real.pi : ℝ) : ℂ) * I)
  have hint_t : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (⟨true⟩ : ULift.{0} Bool)) := by
    refine Integrable.smul_measure ?_ (by simp)
    exact integrable_dirac (by simp)
  have hint_f : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (⟨false⟩ : ULift.{0} Bool)) := by
    refine Integrable.smul_measure ?_ (by simp)
    exact integrable_dirac (by simp)
  rw [coinMeasure, integral_add_measure hint_t hint_f, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [g, rad, ↓reduceIte, Bool.false_eq_true, neg_neg, one_mul, neg_mul,
    Complex.ofReal_neg, Complex.real_smul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private def radFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ULift.{0} Bool)) where
  seq k := ⨆ i ∈ ({i : ℕ | i < k} : Set ℕ),
    MeasurableSpace.comap (fun ω : ℕ → ULift.{0} Bool => ω i) inferInstance
  mono' := fun _ _ hij => biSup_mono fun _ ht => lt_of_lt_of_le ht hij
  le' := fun _ => iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

private lemma batchSize_half (k : ℕ) : batchSize (1 / 2 : ℝ) k = 2 ^ (k + 1) := by
  unfold batchSize
  have hpow : (1 / 2 : ℝ) ^ (-((k : ℝ) + 1)) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    push_cast
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one, pow_succ]
  rw [hpow, Nat.ceil_natCast]

private lemma rpow_half_mul_inv (k : ℕ) :
    (1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) = 1 := by
  have h1 : (1 / 2 : ℝ) ^ (-((k : ℝ) + 1) / 2) = (2 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hsum : ((k : ℝ) + 1) / 2 + -((k : ℝ) + 1) / 2 = 0 := by ring
  rw [hsum, Real.rpow_zero]

private lemma rpow_neg_half_sq (k : ℕ) :
    ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2)) ^ 2 = 1 / (batchSize (1 / 2 : ℝ) k : ℝ) := by
  rw [batchSize_half]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -((k : ℝ) + 1) / 2 * (2 : ℕ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  push_cast
  rfl

private lemma sqrt_batchSize_half_mul (k : ℕ) :
    Real.sqrt (batchSize (1 / 2 : ℝ) k : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) = 1 := by
  have hpos : 0 < (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) := by positivity
  have hsq : (Real.sqrt (batchSize (1 / 2 : ℝ) k : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + 1) / 2)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), rpow_neg_half_sq]
    have hne : (batchSize (1 / 2 : ℝ) k : ℝ) ≠ 0 := by
      rw [batchSize_half]
      positivity
    field_simp
  nlinarith [mul_nonneg (Real.sqrt_nonneg (batchSize (1 / 2 : ℝ) k : ℝ)) hpos.le]

private noncomputable def ceNoise (k : ℕ) (ω : ℕ → ULift.{0} Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * rad (ω k))

private lemma ceNoise_norm_sq (k : ℕ) (ω : ℕ → ULift.{0} Bool) :
    ‖ceNoise k ω‖ ^ 2 = 1 / (batchSize (1 / 2 : ℝ) k : ℝ) := by
  have h : ‖ceNoise k ω‖ ^ 2 = ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * rad (ω k)) ^ 2 := by
    simp only [ceNoise, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (sq_nonneg _)
  rw [h, mul_pow, rad_sq, mul_one, rpow_neg_half_sq]

private lemma ceNoise_coord_mul (k : ℕ) (ω : ℕ → ULift.{0} Bool) (i j : Fin 1) :
    ceNoise k ω i * ceNoise k ω j = 1 / (batchSize (1 / 2 : ℝ) k : ℝ) := by
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  change ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * rad (ω k)) *
      ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * rad (ω k)) = _
  rw [← sq, mul_pow, rad_sq, mul_one, rpow_neg_half_sq]

private lemma ceNoise_isVRNoise :
    IsVRNoise radSpace radFiltration ceNoise 1 (batchSize (1 / 2 : ℝ)) := by
  refine ⟨one_pos, fun k => ?_⟩
  have hmeas_eval : Measurable[radFiltration (k + 1)] (fun ω : ℕ → ULift.{0} Bool => ω k) := by
    have hle : MeasurableSpace.comap (fun ω : ℕ → ULift.{0} Bool => ω k) inferInstance ≤
        radFiltration (k + 1) :=
      le_iSup₂ (f := fun i (_ : i ∈ ({i : ℕ | i < k + 1} : Set ℕ)) =>
        MeasurableSpace.comap (fun ω : ℕ → ULift.{0} Bool => ω i) inferInstance)
        k (Nat.lt_succ_self k)
    exact (Measurable.of_comap_le le_rfl).mono hle le_rfl
  let g : ULift.{0} Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b => WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * rad b)
  have hg_meas : Measurable g := fun _ _ => trivial
  have hsm : StronglyMeasurable[radFiltration (k + 1)] (ceNoise k) :=
    (hg_meas.comp hmeas_eval).stronglyMeasurable
  have hmem : MemLp (ceNoise k) 2 radSpace := by
    refine MemLp.of_bound (hsm.mono (radFiltration.le (k + 1))).aestronglyMeasurable
      ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2)) (ae_of_all _ fun ω => ?_)
    have hnorm : ‖ceNoise k ω‖ = (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) := by
      have hsq := ceNoise_norm_sq k ω
      have h1 : ‖ceNoise k ω‖ ^ 2 = ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2)) ^ 2 := by
        rw [hsq, rpow_neg_half_sq]
      nlinarith [norm_nonneg (ceNoise k ω), Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (-((k : ℝ) + 1) / 2)]
    rw [hnorm]
  have hindep_all : iIndepFun (fun i (ω : ℕ → ULift.{0} Bool) => ω i) radSpace :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  have hindep_k :
      Indep (MeasurableSpace.comap (fun ω : ℕ → ULift.{0} Bool => ω k) inferInstance)
        (radFiltration k) radSpace := by
    have h1 : Indep (⨆ i ∈ ({k} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → ULift.{0} Bool => ω i) inferInstance)
        (⨆ i ∈ ({i : ℕ | i < k} : Set ℕ),
        MeasurableSpace.comap (fun ω : ℕ → ULift.{0} Bool => ω i) inferInstance) radSpace :=
      indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hindep_all
        (by simp [Set.disjoint_singleton_left])
    simpa [radFiltration] using h1
  have hce_zero : radSpace[ceNoise k | radFiltration k] =ᵐ[radSpace] 0 := by
    have hsm_comap : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : ℕ → ULift.{0} Bool => ω k) inferInstance] (ceNoise k) :=
      (hg_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hcond := condExp_indep_eq (measurable_pi_apply k).comap_le (radFiltration.le k)
      hsm_comap hindep_k
    have hint_zero : ∫ ω, ceNoise k ω ∂radSpace = 0 := by
      have hmap : radSpace.map (fun ω : ℕ → ULift.{0} Bool => ω k) = coinMeasure :=
        Measure.infinitePi_map_eval (fun _ : ℕ => coinMeasure) k
      have hcomp : ∫ ω, ceNoise k ω ∂radSpace = ∫ b, g b ∂coinMeasure := by
        rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable hg_meas.aestronglyMeasurable]
        rfl
      rw [hcomp]
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm
        (Integrable.of_bound (μ := coinMeasure) hg_meas.aestronglyMeasurable
          ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2))
          (ae_of_all _ fun b => by
            have : ‖g b‖ = (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) := by
              have h1 : ‖g b‖ ^ 2 = ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2)) ^ 2 := by
                simp only [g, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
                rw [Real.sq_sqrt (sq_nonneg _), mul_pow, rad_sq, mul_one]
              nlinarith [norm_nonneg (g b),
                Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((k : ℝ) + 1) / 2)]
            rw [this]))
      have hcoord : (∫ b, g b ∂coinMeasure) 0 =
          ∫ b, (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) * rad b ∂coinMeasure := by
        simpa [g] using hproj.symm
      rw [hcoord, integral_const_mul, integral_rad_coin, mul_zero]
      rfl
    filter_upwards [hcond] with ω hω
    rw [hω, hint_zero]
    rfl
  have hce_sq : radSpace[fun ω => ‖ceNoise k ω‖ ^ 2 | radFiltration k] ≤ᵐ[radSpace]
      fun _ => (1 : ℝ) ^ 2 / (batchSize (1 / 2 : ℝ) k : ℝ) := by
    have hconst_fn : (fun ω : ℕ → ULift.{0} Bool => ‖ceNoise k ω‖ ^ 2) =
        fun _ => (1 : ℝ) ^ 2 / (batchSize (1 / 2 : ℝ) k : ℝ) := by
      ext ω
      rw [one_pow, ceNoise_norm_sq]
    rw [hconst_fn, condExp_const (radFiltration.le k)]
  exact ⟨hsm, hmem, hce_zero, hce_sq⟩

private lemma ceNoise_assumption2ii :
    Assumption2ii radSpace radFiltration ceNoise (batchSize (1 / 2 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    refine ae_of_all _ fun ω => ?_
    have hconst : (fun k => (batchSize (1 / 2 : ℝ) k : ℝ) *
        (radSpace[fun ω' => ceNoise k ω' 0 * ceNoise k ω' 0 |
          radFiltration k]) ω) = fun _ => (1 : ℝ) := by
      ext k
      have hfn : (fun ω' : ℕ → ULift.{0} Bool => ceNoise k ω' 0 * ceNoise k ω' 0) =
          fun _ => 1 / (batchSize (1 / 2 : ℝ) k : ℝ) := by
        ext ω'
        exact ceNoise_coord_mul k ω' 0 0
      rw [hfn, condExp_const (radFiltration.le k)]
      have hne : (batchSize (1 / 2 : ℝ) k : ℝ) ≠ 0 := by rw [batchSize_half]; positivity
      field_simp
    rw [hconst]
    simp only [Matrix.one_apply_eq]
    exact tendsto_const_nhds
  · intro i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    have hconst : (fun k => (batchSize (1 / 2 : ℝ) k : ℝ) *
        ∫ ω, ceNoise k ω 0 * ceNoise k ω 0 ∂radSpace) = fun _ => (1 : ℝ) := by
      ext k
      have hfn : (fun ω : ℕ → ULift.{0} Bool => ceNoise k ω 0 * ceNoise k ω 0) =
          fun _ => 1 / (batchSize (1 / 2 : ℝ) k : ℝ) := by
        ext ω
        exact ceNoise_coord_mul k ω 0 0
      rw [hfn, integral_const]
      simp only [probReal_univ, one_smul]
      have hne : (batchSize (1 / 2 : ℝ) k : ℝ) ≠ 0 := by rw [batchSize_half]; positivity
      field_simp
    rw [hconst]
    simp only [Matrix.one_apply_eq]
    exact tendsto_const_nhds
  · intro _ _
    refine ⟨1, fun r hr k => ?_⟩
    have hempty : ∀ ω : ℕ → ULift.{0} Bool,
        ω ∉ {ω' | r < ‖Real.sqrt (batchSize (1 / 2 : ℝ) k : ℝ) • ceNoise k ω'‖} := by
      intro ω hmem
      change r < ‖Real.sqrt (batchSize (1 / 2 : ℝ) k : ℝ) • ceNoise k ω‖ at hmem
      have hnorm : ‖Real.sqrt (batchSize (1 / 2 : ℝ) k : ℝ) • ceNoise k ω‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hcn : ‖ceNoise k ω‖ = (2 : ℝ) ^ (-((k : ℝ) + 1) / 2) := by
          have hsq := ceNoise_norm_sq k ω
          have h1 : ‖ceNoise k ω‖ ^ 2 = ((2 : ℝ) ^ (-((k : ℝ) + 1) / 2)) ^ 2 := by
            rw [hsq, rpow_neg_half_sq]
          nlinarith [norm_nonneg (ceNoise k ω),
            Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((k : ℝ) + 1) / 2)]
        rw [hcn, sqrt_batchSize_half_mul]
      linarith
    have hind : (Set.indicator
        {ω' | r < ‖Real.sqrt (batchSize (1 / 2 : ℝ) k : ℝ) • ceNoise k ω'‖}
        (fun ω' => ENNReal.ofReal
          (‖Real.sqrt (batchSize (1 / 2 : ℝ) k : ℝ) • ceNoise k ω'‖ ^ 2))) = 0 := by
      ext ω
      rw [Set.indicator_of_notMem (hempty ω)]
      rfl
    rw [hind]
    simp

/-- Quadratic objective `f(z) = (1/2) ‖z‖²` on `ℝ¹`. -/
private noncomputable def quadF (z : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ⟪z, z⟫

private lemma gradient_quadF (z : EuclideanSpace ℝ (Fin 1)) : gradient quadF z = z := by
  have hfd := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul (1 / 2 : ℝ)
  have hg : HasGradientAt quadF z z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, id_eq, smul_eq_mul]
    rw [real_inner_comm v z]
    ring
  exact hg.gradient

private lemma smoothStronglyConvex_quadF : SmoothStronglyConvex quadF 1 1 := by
  refine ⟨?_, one_pos, ?_, one_pos, ?_⟩
  · have hcont : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * ⟪x, x⟫) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
    exact hcont
  · intro x x'
    rw [gradient_quadF, gradient_quadF, one_mul]
  · intro x x'
    rw [gradient_quadF, gradient_quadF, one_mul, real_inner_self_eq_norm_sq]

private lemma sigma2_counterexample :
    Sigma2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ((2 : ℝ) • 1) := by
  unfold Sigma2 lyapSum
  have hP : P2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) •
        Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 := by
    simp [P2, accelBlock]
  have hP2_zero : P2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2 = 0 := by
    rw [hP, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply]
    simp
  have hP_pow_zero : ∀ t : ℕ, 2 ≤ t →
      P2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ t = 0 := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [pow_add, hP2_zero, mul_zero]
  have hfin : ∑' t : ℕ, P2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ t *
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 *
      (P2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ t).transpose =
      ∑ t ∈ Finset.range 2, P2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ t *
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 *
        (P2 (1 / 2 : ℝ) 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ t).transpose := by
    refine tsum_eq_sum fun t ht => ?_
    rw [Finset.mem_range, not_lt] at ht
    rw [hP_pow_zero t ht, zero_mul, zero_mul]
  rw [hfin, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, Matrix.transpose_one, mul_one, pow_one]
  have hsq_half : ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) * ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rw [hP, Matrix.transpose_smul, Matrix.fromBlocks_transpose, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.fromBlocks_multiply, smul_smul, hsq_half]
  simp [Matrix.fromBlocks_add, Matrix.fromBlocks_smul]

private lemma sigma2_posSemidef :
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  · intro x
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.zero_apply, Matrix.smul_apply,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inr 0))]

end Counterexample

theorem solution : ¬ (∀ {m : ℕ} {Ω : Type} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (L η ν RD α γ β ρ₂ : ℝ) (x0 xstar : EuclideanSpace ℝ (Fin m))
    (H S0 : Matrix (Fin m) (Fin m) ℝ) (w x y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hA1 : SmoothStronglyConvex f L η) (hmin : ∀ z, f xstar ≤ f z)
    (hA2i : Assumption2i f xstar H RD)
    (hw : IsVRNoise μ ℱ w ν (batchSize ρ₂)) (hA2ii : Assumption2ii μ ℱ w (batchSize ρ₂) S0)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hγ : γ = Real.sqrt (α * η)) (hβ : β = (1 - γ) / (1 + γ))
    (hρ : 1 - γ < ρ₂) (hρ1 : ρ₂ < 1)
    (hrun : IsAlg2Run f α β x0 w x y),
    specRad (P2 ρ₂ α β H) < 1 ∧
    Summable (fun t : ℕ =>
      P2 ρ₂ α β H ^ t * Matrix.fromBlocks S0 0 0 0 * (P2 ρ₂ α β H ^ t).transpose) ∧
    TendstoInDistribution
      (fun (k : ℕ) (ω : Ω) =>
        (α⁻¹ * ρ₂ ^ (-(k : ℝ) / 2)) • stack (y k ω - xstar) (y (k - 1) ω - xstar))
      atTop id (fun _ => μ) (multivariateGaussian 0 (Sigma2 ρ₂ α β H S0))) := by
  intro hmain
  let y : ℕ → (ℕ → ULift.{0} Bool) → EuclideanSpace ℝ (Fin 1) := fun k ω =>
    match k with
    | 0 => 0
    | k + 1 => -ceNoise k ω
  have hrun : IsAlg2Run quadF 1 0 0 ceNoise y y := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun k ω => ⟨?_, ?_⟩⟩
    · simp [y, gradient_quadF]
    · simp
  have hA2i : Assumption2i quadF 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    refine ⟨one_pos, fun z => ?_⟩
    have hsub : gradient quadF z - Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (z - 0) = 0 := by
      ext i
      simp [gradient_quadF]
    rw [hsub, norm_zero]
    positivity
  have hmin : ∀ z : EuclideanSpace ℝ (Fin 1), quadF 0 ≤ quadF z := fun z => by
    simp only [quadF, inner_zero_right, mul_zero]
    exact mul_nonneg (by norm_num) (real_inner_self_nonneg)
  have hres := hmain (m := 1) (Ω := ℕ → ULift.{0} Bool)
    radSpace radFiltration quadF 1 1 1 1 1 1 0 (1 / 2) 0 0 1 1 ceNoise y y
    smoothStronglyConvex_quadF hmin hA2i
    ceNoise_isVRNoise ceNoise_assumption2ii
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hrun
  have htd := hres.2.2
  rw [sigma2_counterexample] at htd
  let uVec : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    stack (WithLp.toLp 2 (fun _ : Fin 1 => Real.pi)) 0
  have hchar := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htd.tendsto) uVec
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hchar
  have hgauss : charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ((2 : ℝ) • 1))) uVec =
      Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFun_multivariateGaussian sigma2_posSemidef uVec]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1
    have hquad : uVec.ofLp ⬝ᵥ
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ((2 : ℝ) • 1)).mulVec uVec.ofLp =
        Real.pi ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, uVec, stack,
        WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, PiLp.zero_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.zero_apply, Matrix.smul_apply,
        smul_eq_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add]
      ring
    rw [hquad]
    push_cast
    ring
  rw [hgauss] at hchar
  have hval : ∀ k : ℕ, 1 ≤ k →
      charFun (radSpace.map (fun ω =>
        ((1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (-(k : ℝ) / 2)) •
          stack (y k ω - 0) (y (k - 1) ω - 0))) uVec = -1 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm := htd.forall_aemeasurable (j + 1)
    rw [charFun_apply, integral_map hm (by fun_prop)]
    have hmap : radSpace.map (fun ω : ℕ → ULift.{0} Bool => ω j) = coinMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ => coinMeasure) j
    have heq : (fun ω : ℕ → ULift.{0} Bool =>
        Complex.exp (⟪((1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ)) / 2)) •
          stack (y (j + 1) ω - 0) (y (j + 1 - 1) ω - 0), uVec⟫ * I)) =
        fun ω => Complex.exp (((-rad (ω j) * Real.pi : ℝ) : ℂ) * I) := by
      ext ω
      congr 2
      have hinner : ⟪((1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ)) / 2)) •
          stack (y (j + 1) ω - 0) (y (j + 1 - 1) ω - 0), uVec⟫ = -rad (ω j) * Real.pi := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
          Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, uVec, stack,
          Sum.elim_inl, Sum.elim_inr, PiLp.zero_apply, zero_mul, add_zero, sub_zero, inv_one,
          one_mul, y, PiLp.neg_apply, ceNoise]
        have hcast : -(((j + 1 : ℕ) : ℝ)) / 2 = -((j : ℝ) + 1) / 2 := by push_cast; ring
        rw [hcast]
        have hmul := rpow_half_mul_inv j
        linear_combination -(Real.pi * rad (ω j)) * hmul
      rw [hinner]
    rw [heq]
    have hmeas_c : Measurable (fun b : ULift.{0} Bool =>
        Complex.exp (((-rad b * Real.pi : ℝ) : ℂ) * I)) := fun _ _ => trivial
    have hcomp : ∫ ω, Complex.exp (((-rad (ω j) * Real.pi : ℝ) : ℂ) * I) ∂radSpace =
        ∫ b, Complex.exp (((-rad b * Real.pi : ℝ) : ℂ) * I) ∂coinMeasure := by
      rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable hmeas_c.aestronglyMeasurable]
    rw [hcomp, integral_cexp_rad_pi_coin]
  have hlim_neg_one : Tendsto
      (fun k : ℕ => charFun (radSpace.map (fun ω =>
        ((1 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (-(k : ℝ) / 2)) •
          stack (y k ω - 0) (y (k - 1) ω - 0))) uVec)
      atTop (𝓝 (-1 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (hval k hk).symm
  have heq_lim : (-1 : ℂ) = Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) / 2) :=
    tendsto_nhds_unique hlim_neg_one hchar
  have hre := congrArg Complex.re heq_lim
  simp only [Complex.neg_re, Complex.one_re,
    show -((Real.pi ^ 2 : ℝ) : ℂ) / 2 = ((-(Real.pi ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  linarith [Real.exp_pos (-(Real.pi ^ 2 / 2))]
