-- Prove2me | solution 1 for VSPSqrt.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:17:38.812788+00:00
-- url     : https://prove2.me/submissions/f5b60908-969c-455f-90d4-506156d03d5d

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Lemma65Aux

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instGaussGauss (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

section AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All finite moments. -/
def AllLp (P : Measure Ω) (f : Ω → ℂ) : Prop := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P

lemma holder_two (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

lemma AllLp.mul {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x * g x) := by
  intro p hp
  have h2 : (2 * p) ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have := holder_two p
  exact (hg (2 * p) h2).mul' (hf (2 * p) h2)

lemma AllLp.add {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x + g x) := fun p hp => (hf p hp).add (hg p hp)

lemma AllLp.sub {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x - g x) := fun p hp => (hf p hp).sub (hg p hp)

lemma AllLp.const_mul {f : Ω → ℂ} (hf : AllLp P f) (c : ℂ) :
    AllLp P (fun x => c * f x) := fun p hp => (hf p hp).const_mul c

lemma AllLp.const [IsFiniteMeasure P] (c : ℂ) : AllLp P (fun _ => c) :=
  fun _ _ => memLp_const c

lemma AllLp.prod [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllLp.const (P := P) 1
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AllLp.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∑ i ∈ s, f i x) := by
  intro p hp
  exact memLp_finsetSum s (fun i hi => hf i hi p hp)

lemma AllLp.integrable {f : Ω → ℂ} (hf : AllLp P f) : Integrable f P :=
  memLp_one_iff_integrable.1 (hf 1 ENNReal.one_ne_top)

lemma AllLp.comp_mp {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {T : Ω' → Ω}
    (hT : MeasurePreserving T Q P) {f : Ω → ℂ} (hf : AllLp P f) : AllLp Q (fun x => f (T x)) :=
  fun p hp => (hf p hp).comp_measurePreserving hT

end AllLp

lemma allLp_coord (N : ℕ) (n : Fin N) : AllLp (gaussVec N) (fun v => ((v n : ℝ) : ℂ)) := by
  intro p hp
  have := IsGaussian.memLp_dual (gaussVec N) (EuclideanSpace.proj n) p hp
  exact this.ofReal




/-- `E1 = (ℝ^N)^r` with the Euclidean norm. -/
abbrev E1 (N r : ℕ) := PiLp 2 (fun _ : Fin r => Vec N)
abbrev E2 (N r : ℕ) := WithLp 2 (E1 N r × E1 N r)
abbrev Ω₂ (N r : ℕ) := (Fin r → Vec N) × (Fin r → Vec N)

lemma pi_gauss_eq (N r : ℕ) :
    Measure.pi (fun _ : Fin r => gaussVec N) = (stdGaussian (E1 N r)).map WithLp.ofLp := by
  symm
  rw [← charFun_eq_pi_iff]
  intro t
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : E1 N r → E1 N r) = id := by
    funext x; simp
  rw [this, Measure.map_id, charFun_stdGaussian]
  simp only [gaussVec, charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  exact_mod_cast PiLp.norm_sq_eq_of_L2 _ t

lemma prod_gauss_eq (N r : ℕ) :
    (stdGaussian (E1 N r)).prod (stdGaussian (E1 N r)) =
      (stdGaussian (E2 N r)).map WithLp.ofLp := by
  symm
  rw [← charFun_eq_prod_iff]
  intro t
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : E2 N r → E2 N r) = id := by
    funext x; simp
  rw [this, Measure.map_id, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  rw [← add_div, ← neg_add]
  congr 2
  exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 t

/-- The map `E2 → Ω₂`. -/
def Φ (N r : ℕ) (x : E2 N r) : Ω₂ N r :=
  (WithLp.ofLp (WithLp.ofLp x).1, WithLp.ofLp (WithLp.ofLp x).2)

lemma measurable_Φ (N r : ℕ) : Measurable (Φ N r) := by
  unfold Φ; fun_prop

lemma rho_eq (N r : ℕ) :
    (Measure.pi (fun _ : Fin r => gaussVec N)).prod (Measure.pi (fun _ : Fin r => gaussVec N)) =
      (stdGaussian (E2 N r)).map (Φ N r) := by
  rw [pi_gauss_eq, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), prod_gauss_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Law of the normalized sum. -/
lemma map_sum_eq (N r : ℕ) (hr : 1 ≤ r) :
    (Measure.pi (fun _ : Fin r => gaussVec N)).map
      (fun X : Fin r → Vec N => (Real.sqrt r)⁻¹ • ∑ i, X i) = gaussVec N := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ X : Fin r → Vec N,
      cexp (((inner ℝ ((Real.sqrt r)⁻¹ • ∑ i, X i) t : ℝ) : ℂ) * I) =
        ∏ i, cexp (((inner ℝ (X i) ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I) := by
    intro X
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
    simp_rw [real_inner_smul_right]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => cexp (((inner ℝ x ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I))]
  simp only [← charFun_apply, gaussVec, charFun_stdGaussian, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  push_cast
  rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr'.le]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  push_cast
  field_simp

/-- The rotation of the residuals by `θ`, fixing the means. -/
noncomputable def rot (N r : ℕ) (θ : ℝ) (x : Ω₂ N r) : Ω₂ N r :=
  (fun i => Real.cos θ • x.1 i - Real.sin θ • x.2 i
      + ((1 - Real.cos θ) / r) • ∑ t, x.1 t + (Real.sin θ / r) • ∑ t, x.2 t,
   fun i => Real.sin θ • x.1 i + Real.cos θ • x.2 i
      - (Real.sin θ / r) • ∑ t, x.1 t + ((1 - Real.cos θ) / r) • ∑ t, x.2 t)

noncomputable def rotL (N r : ℕ) (θ : ℝ) : Ω₂ N r →ₗ[ℝ] Ω₂ N r where
  toFun := rot N r θ
  map_add' x y := by
    ext i n <;> simp [rot, Finset.sum_add_distrib] <;> ring
  map_smul' c x := by
    ext i n <;> simp [rot, ← Finset.mul_sum] <;> ring

noncomputable def ΦL (N r : ℕ) : E2 N r ≃ₗ[ℝ] Ω₂ N r :=
  (WithLp.linearEquiv 2 ℝ _).trans
    (LinearEquiv.prodCongr (WithLp.linearEquiv 2 ℝ _) (WithLp.linearEquiv 2 ℝ _))

lemma ΦL_apply (N r : ℕ) (x : E2 N r) : ΦL N r x = Φ N r x := rfl

lemma rot_norm_aux (r : ℕ) (hr : (r : ℝ) ≠ 0) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (Y Z : Fin r → ℝ) :
    ∑ i, ((c * Y i - s * Z i + (1 - c) / r * ∑ t, Y t + s / r * ∑ t, Z t) ^ 2 +
      (s * Y i + c * Z i - s / r * ∑ t, Y t + (1 - c) / r * ∑ t, Z t) ^ 2) =
    ∑ i, (Y i ^ 2 + Z i ^ 2) := by
  set A := ∑ t, Y t with hA
  set B := ∑ t, Z t with hB
  have key : ∀ i, (c * Y i - s * Z i + (1 - c) / r * A + s / r * B) ^ 2 +
      (s * Y i + c * Z i - s / r * A + (1 - c) / r * B) ^ 2 =
      (Y i ^ 2 + Z i ^ 2) + (2 * ((c - 1) * (A / r) + s * (B / r))) * Y i
        + (2 * (-s * (A / r) + (c - 1) * (B / r))) * Z i
        + (2 - 2 * c) * ((A / r) ^ 2 + (B / r) ^ 2) := by
    intro i
    linear_combination ((Y i ^ 2 + Z i ^ 2) - 2 * (A / r) * Y i - 2 * (B / r) * Z i
      + ((A / r) ^ 2 + (B / r) ^ 2)) * hcs
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hA, ← hB, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma rot_normsq (N r : ℕ) (hr : (r : ℝ) ≠ 0) (θ : ℝ) (x : Ω₂ N r) :
    ∑ i, (‖(rot N r θ x).1 i‖ ^ 2 + ‖(rot N r θ x).2 i‖ ^ 2) =
      ∑ i, (‖x.1 i‖ ^ 2 + ‖x.2 i‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := rot_norm_aux r hr (Real.cos θ) (Real.sin θ) (by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ)
    (fun i => x.1 i n) (fun i => x.2 i n)
  simpa [rot] using this

lemma normsq_E2 (N r : ℕ) (y : E2 N r) :
    ‖y‖ ^ 2 = ∑ i, (‖(Φ N r y).1 i‖ ^ 2 + ‖(Φ N r y).2 i‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Finset.sum_add_distrib]
  rfl

noncomputable def rotE (N r : ℕ) (hr : (r : ℝ) ≠ 0) (θ : ℝ) : E2 N r →ₗᵢ[ℝ] E2 N r where
  toLinearMap := (ΦL N r).symm.toLinearMap ∘ₗ rotL N r θ ∘ₗ (ΦL N r).toLinearMap
  norm_map' x := by
    have h : Φ N r ((ΦL N r).symm (rotL N r θ (ΦL N r x))) = rot N r θ (Φ N r x) := by
      rw [← ΦL_apply, LinearEquiv.apply_symm_apply]; rfl
    have : ‖(ΦL N r).symm (rotL N r θ (ΦL N r x))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [normsq_E2, normsq_E2, h, rot_normsq N r hr]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma measurable_rot (N r : ℕ) (θ : ℝ) : Measurable (rot N r θ) := by
  unfold rot; fun_prop

lemma rot_comp_Φ (N r : ℕ) (hr : (r : ℝ) ≠ 0) (θ : ℝ) :
    rot N r θ ∘ Φ N r = Φ N r ∘ ((rotE N r hr θ).toLinearIsometryEquiv rfl) := by
  funext x
  simp only [Function.comp_apply, LinearIsometry.coe_toLinearIsometryEquiv]
  rw [← ΦL_apply, ← ΦL_apply]
  show _ = ΦL N r ((ΦL N r).symm (rotL N r θ (ΦL N r x)))
  rw [LinearEquiv.apply_symm_apply]; rfl


lemma rho_rot (N r : ℕ) (hr : (r : ℝ) ≠ 0) (θ : ℝ) :
    ((Measure.pi (fun _ : Fin r => gaussVec N)).prod
      (Measure.pi (fun _ : Fin r => gaussVec N))).map (rot N r θ) =
    (Measure.pi (fun _ : Fin r => gaussVec N)).prod (Measure.pi (fun _ : Fin r => gaussVec N)) := by
  rw [rho_eq, Measure.map_map (measurable_rot N r θ) (measurable_Φ N r), rot_comp_Φ N r hr θ,
    ← Measure.map_map (measurable_Φ N r) (LinearIsometryEquiv.continuous _).measurable,
    stdGaussian_map]


section Coords
variable (N r : ℕ)

/-- The normalized sums `Ȳ, Z̄`. -/
noncomputable def Ybar (x : Ω₂ N r) : Vec N := (Real.sqrt r)⁻¹ • ∑ t, x.1 t
noncomputable def Zbar (x : Ω₂ N r) : Vec N := (Real.sqrt r)⁻¹ • ∑ t, x.2 t
noncomputable def mbar (x : Ω₂ N r) : Vec N × Vec N := (Ybar N r x, Zbar N r x)

/-- `W̄ / √r` in coordinates. -/
noncomputable def Am (x : Ω₂ N r) (n : Fin N) : ℂ :=
  ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Ybar N r x n : ℂ) + I * (Zbar N r x n : ℂ))

/-- The complex residual `W_i - W̄/√r`. -/
noncomputable def ω (x : Ω₂ N r) (i : Fin r) (n : Fin N) : ℂ :=
  ((x.1 i n : ℂ) + I * (x.2 i n : ℂ)) - Am N r x n

lemma measurable_mbar : Measurable (mbar N r) := by
  unfold mbar Ybar Zbar; fun_prop

variable {N r}

lemma sum_rot1 (hr : (r : ℝ) ≠ 0) (θ : ℝ) (x : Ω₂ N r) :
    ∑ t, (rot N r θ x).1 t = ∑ t, x.1 t := by
  ext n
  simp [rot, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

lemma sum_rot2 (hr : (r : ℝ) ≠ 0) (θ : ℝ) (x : Ω₂ N r) :
    ∑ t, (rot N r θ x).2 t = ∑ t, x.2 t := by
  ext n
  simp [rot, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

lemma mbar_rot (hr : (r : ℝ) ≠ 0) (θ : ℝ) (x : Ω₂ N r) :
    mbar N r (rot N r θ x) = mbar N r x := by
  simp only [mbar, Ybar, Zbar, sum_rot1 hr, sum_rot2 hr]

lemma Am_rot (hr : (r : ℝ) ≠ 0) (θ : ℝ) (x : Ω₂ N r) (n : Fin N) :
    Am N r (rot N r θ x) n = Am N r x n := by
  simp only [Am, Ybar, Zbar, sum_rot1 hr, sum_rot2 hr]

lemma Am_eq (hr : (r : ℝ) ≠ 0) (x : Ω₂ N r) (n : Fin N) :
    Am N r x n = (r : ℂ)⁻¹ * (((∑ t, x.1 t n : ℝ) : ℂ) + I * ((∑ t, x.2 t n : ℝ) : ℂ)) := by
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero h0]; exact hr
  have hsq : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.ofReal_natCast]
  simp only [Am, Ybar, Zbar, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [← hsq]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_inv]
  field_simp

lemma ω_rot (hr : (r : ℝ) ≠ 0) (θ : ℝ) (x : Ω₂ N r) (i : Fin r) (n : Fin N) :
    ω N r (rot N r θ x) i n = cexp (θ * I) * ω N r x i n := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [ω, Am_rot hr]
  rw [Am_eq hr, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [rot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  push_cast
  field_simp
  linear_combination (Complex.sin θ * ∑ t, (x.2 t n : ℂ) - Complex.sin θ * (r : ℂ) * (x.2 i n : ℂ)) *
    Complex.I_sq

end Coords


noncomputable abbrev μr (N r : ℕ) : Measure (Fin r → Vec N) := Measure.pi fun _ => gaussVec N
noncomputable abbrev ρ (N r : ℕ) : Measure (Ω₂ N r) := (μr N r).prod (μr N r)

lemma integrable_ind_mul {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) {S : Ω → β} (hS : Measurable S) {C : Set β}
    (hC : MeasurableSet C) :
    Integrable (fun x => C.indicator (fun _ => (1 : ℂ)) (S x) * f x) P := by
  refine (hf.indicator (hS hC)).congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : S x ∈ C <;> simp [Set.indicator, h]

section Main
variable {N r : ℕ}

lemma allLp_fst (i : Fin r) (n : Fin N) : AllLp (ρ N r) (fun x => ((x.1 i n : ℝ) : ℂ)) := by
  have hmp : MeasurePreserving (fun x : Ω₂ N r => x.1 i) (ρ N r) (gaussVec N) :=
    (measurePreserving_eval _ i).comp measurePreserving_fst
  exact (allLp_coord N n).comp_mp hmp

lemma allLp_snd (i : Fin r) (n : Fin N) : AllLp (ρ N r) (fun x => ((x.2 i n : ℝ) : ℂ)) := by
  have hmp : MeasurePreserving (fun x : Ω₂ N r => x.2 i) (ρ N r) (gaussVec N) :=
    (measurePreserving_eval _ i).comp measurePreserving_snd
  exact (allLp_coord N n).comp_mp hmp

lemma allLp_W (i : Fin r) (n : Fin N) :
    AllLp (ρ N r) (fun x => ((x.1 i n : ℝ) : ℂ) + I * ((x.2 i n : ℝ) : ℂ)) :=
  (allLp_fst i n).add ((allLp_snd i n).const_mul I)

lemma allLp_Am (hr : (r : ℝ) ≠ 0) (n : Fin N) : AllLp (ρ N r) (fun x => Am N r x n) := by
  have : (fun x => Am N r x n) = fun x => (r : ℂ)⁻¹ *
      ((∑ t, ((x.1 t n : ℝ) : ℂ)) + I * ∑ t, ((x.2 t n : ℝ) : ℂ)) := by
    funext x; rw [Am_eq hr]; push_cast; rfl
  rw [this]
  exact (AllLp.add (AllLp.sum _ fun t _ => allLp_fst t n)
    ((AllLp.sum _ fun t _ => allLp_snd t n).const_mul I)).const_mul _

lemma allLp_ω (hr : (r : ℝ) ≠ 0) (i : Fin r) (n : Fin N) :
    AllLp (ρ N r) (fun x => ω N r x i n) :=
  (allLp_W i n).sub (allLp_Am hr n)

lemma rho_rot' (hr : (r : ℝ) ≠ 0) (θ : ℝ) : (ρ N r).map (rot N r θ) = ρ N r :=
  rho_rot N r hr θ

/-- One term of the expansion of `∏ (W̄/√r + ω_i)`. -/
noncomputable def term (idx : Fin r → Fin N) (t : Finset (Fin r)) (x : Ω₂ N r) : ℂ :=
  (∏ i ∈ t, ω N r x i (idx i)) * ∏ i ∈ Finset.univ \ t, Am N r x (idx i)

lemma allLp_term (hr : (r : ℝ) ≠ 0) (idx : Fin r → Fin N) (t : Finset (Fin r)) :
    AllLp (ρ N r) (term idx t) :=
  (AllLp.prod t fun i _ => allLp_ω hr i (idx i)).mul
    (AllLp.prod _ fun i _ => allLp_Am hr (idx i))

lemma term_rot (hr : (r : ℝ) ≠ 0) (idx : Fin r → Fin N) (t : Finset (Fin r)) (θ : ℝ)
    (x : Ω₂ N r) : term idx t (rot N r θ x) = cexp (θ * I) ^ t.card * term idx t x := by
  simp only [term, ω_rot hr, Am_rot hr, Finset.prod_mul_distrib, Finset.prod_const]
  ring

lemma term_vanish (hr : (r : ℝ) ≠ 0) (idx : Fin r → Fin N) (t : Finset (Fin r))
    (ht : t ≠ ∅) (C : Set (Vec N × Vec N)) (hC : MeasurableSet C) :
    ∫ x, C.indicator (fun _ => (1 : ℂ)) (mbar N r x) * term idx t x ∂(ρ N r) = 0 := by
  set J := ∫ x, C.indicator (fun _ => (1 : ℂ)) (mbar N r x) * term idx t x ∂(ρ N r) with hJ
  have hint := integrable_ind_mul (allLp_term hr idx t).integrable (measurable_mbar N r) hC
  have hθ : ∀ θ : ℝ, J = cexp (θ * I) ^ t.card * J := by
    intro θ
    calc J = ∫ x, C.indicator (fun _ => (1 : ℂ)) (mbar N r x) * term idx t x
          ∂((ρ N r).map (rot N r θ)) := by rw [rho_rot' hr]
      _ = ∫ x, C.indicator (fun _ => (1 : ℂ)) (mbar N r (rot N r θ x)) *
            term idx t (rot N r θ x) ∂(ρ N r) := by
          rw [integral_map (measurable_rot N r θ).aemeasurable]
          rw [rho_rot' hr]; exact hint.aestronglyMeasurable
      _ = ∫ x, cexp (θ * I) ^ t.card *
            (C.indicator (fun _ => (1 : ℂ)) (mbar N r x) * term idx t x) ∂(ρ N r) := by
          congr 1; funext x; rw [mbar_rot hr, term_rot hr]; ring
      _ = _ := integral_const_mul _ _
  have hk : (t.card : ℝ) ≠ 0 := by
    have : 0 < t.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ht)
    exact_mod_cast this.ne'
  have h := hθ (Real.pi / t.card)
  rw [← Complex.exp_nat_mul] at h
  have h2 : (t.card : ℂ) * (((Real.pi / t.card : ℝ) : ℂ) * I) = Real.pi * I := by
    have : (t.card : ℂ) ≠ 0 := by exact_mod_cast hk
    push_cast; field_simp
  rw [h2, Complex.exp_pi_mul_I] at h
  linear_combination h / 2

/-- The set-integral form of part (c). -/
lemma setInt_c (hr : (r : ℝ) ≠ 0) (idx : Fin r → Fin N) (C : Set (Vec N × Vec N))
    (hC : MeasurableSet C) :
    ∫ x, C.indicator (fun _ => (1 : ℂ)) (mbar N r x) *
        ∏ i, (((x.1 i (idx i) : ℝ) : ℂ) + I * ((x.2 i (idx i) : ℝ) : ℂ)) ∂(ρ N r) =
      ∫ x, C.indicator (fun _ => (1 : ℂ)) (mbar N r x) * ∏ i, Am N r x (idx i) ∂(ρ N r) := by
  have hW : ∀ x : Ω₂ N r, ∏ i, (((x.1 i (idx i) : ℝ) : ℂ) + I * ((x.2 i (idx i) : ℝ) : ℂ)) =
      ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset, term idx t x := by
    intro x
    simp only [term]
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [ω]
  simp_rw [hW, Finset.mul_sum]
  rw [integral_finsetSum _ fun t _ =>
    integrable_ind_mul (allLp_term hr idx t).integrable (measurable_mbar N r) hC]
  rw [Finset.sum_eq_single (∅ : Finset (Fin r)) (fun t _ ht => term_vanish hr idx t ht C hC)
    (by simp)]
  simp [term]

end Main


lemma setIntegral_eq_ind_mul {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} (f : Ω → ℂ) {S : Ω → β} (hS : Measurable S) {C : Set β}
    (hC : MeasurableSet C) :
    ∫ x in S ⁻¹' C, f x ∂P = ∫ x, C.indicator (fun _ => (1 : ℂ)) (S x) * f x ∂P := by
  rw [← integral_indicator (hS hC)]
  congr 1; funext x
  by_cases h : S x ∈ C <;> simp [Set.indicator, h]

section PartC
variable {N r : ℕ}

lemma prod_Am (x : Ω₂ N r) (idx : Fin r → Fin N) :
    ∏ i, Am N r x (idx i) = ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ *
      ∏ i, (((Ybar N r x (idx i) : ℝ) : ℂ) + I * ((Zbar N r x (idx i) : ℝ) : ℂ)) := by
  simp only [Am, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [inv_pow]

lemma part_c (hr : 1 ≤ r) (idx : Fin r → Fin N) :
    (ρ N r)[fun x => ∏ i, (((x.1 i (idx i) : ℝ) : ℂ) + I * ((x.2 i (idx i) : ℝ) : ℂ)) |
        MeasurableSpace.comap (mbar N r) inferInstance] =ᵐ[ρ N r]
      fun x => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ *
        ∏ i, (((Ybar N r x (idx i) : ℝ) : ℂ) + I * ((Zbar N r x (idx i) : ℝ) : ℂ)) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hm : MeasurableSpace.comap (mbar N r) inferInstance ≤ (inferInstance : MeasurableSpace (Ω₂ N r)) :=
    (measurable_mbar N r).comap_le
  have hfun : (fun x => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ *
        ∏ i, (((Ybar N r x (idx i) : ℝ) : ℂ) + I * ((Zbar N r x (idx i) : ℝ) : ℂ))) =
      fun x => ∏ i, Am N r x (idx i) := by
    funext x; rw [prod_Am]
  rw [hfun]
  have hint : AllLp (ρ N r) (fun x => ∏ i, Am N r x (idx i)) :=
    AllLp.prod _ fun i _ => allLp_Am hr' (idx i)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ?_ ?_ ?_ ?_).symm
  · exact (AllLp.prod _ fun i _ => allLp_W i (idx i)).integrable
  · exact fun s _ _ => hint.integrable.integrableOn
  · rintro s ⟨C, hC, rfl⟩ _
    rw [setIntegral_eq_ind_mul _ (measurable_mbar N r) hC,
      setIntegral_eq_ind_mul _ (measurable_mbar N r) hC, setInt_c hr' idx C hC]
  · have hcont : Continuous (fun p : Vec N × Vec N => ∏ i, ((Real.sqrt r : ℝ) : ℂ)⁻¹ *
        (((p.1 (idx i) : ℝ) : ℂ) + I * ((p.2 (idx i) : ℝ) : ℂ))) := by fun_prop
    have : (fun x => ∏ i, Am N r x (idx i)) = (fun p : Vec N × Vec N => ∏ i,
        ((Real.sqrt r : ℝ) : ℂ)⁻¹ * (((p.1 (idx i) : ℝ) : ℂ) + I * ((p.2 (idx i) : ℝ) : ℂ))) ∘
        mbar N r := rfl
    rw [this]
    exact (hcont.measurable.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

end PartC


section PartA
variable {N r : ℕ}

lemma ind_prod_univ {α β : Type*} (C : Set α) (a : α) (b : β) :
    (C ×ˢ (Set.univ : Set β)).indicator (fun _ => (1 : ℂ)) (a, b) =
      C.indicator (fun _ => (1 : ℂ)) a := by
  by_cases h : a ∈ C <;> simp [h]

/-- The normalized sum `X̄`. -/
noncomputable def Sf (N r : ℕ) (X : Fin r → Vec N) : Vec N := (Real.sqrt r)⁻¹ • ∑ i, X i

lemma measurable_Sf : Measurable (Sf N r) := by unfold Sf; fun_prop

lemma coord_mean_zero (n : Fin N) : ∫ z, ((z n : ℝ) : ℂ) ∂(gaussVec N) = 0 := by
  rw [integral_complex_ofReal]
  have : ∫ z, z n ∂(gaussVec N) = ∫ z, (EuclideanSpace.proj n : StrongDual ℝ (Vec N)) z
      ∂(gaussVec N) := rfl
  rw [this, Complex.ofReal_eq_zero]
  unfold gaussVec
  exact integral_strongDual_stdGaussian (E := Vec N) _

lemma prod_mean (idx : Fin r → Fin N) (X : Fin r → Vec N) :
    ((∏ i, X i (idx i) : ℝ) : ℂ) =
      ∫ Z, ∏ i, (((X i (idx i) : ℝ) : ℂ) + I * ((Z i (idx i) : ℝ) : ℂ)) ∂(μr N r) := by
  rw [integral_fintype_prod_eq_prod
    (f := fun i (z : Vec N) => ((X i (idx i) : ℝ) : ℂ) + I * ((z (idx i) : ℝ) : ℂ))]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_add (integrable_const _) ((allLp_coord N (idx i)).integrable.const_mul I),
    integral_const, integral_const_mul, coord_mean_zero]
  simp

lemma herm_eq (idx : Fin r → Fin N) (hr : 1 ≤ r) (y : Vec N) :
    ∫ Z, ∏ i, (((y (idx i) : ℝ) : ℂ) + I * ((Sf N r Z (idx i) : ℝ) : ℂ)) ∂(μr N r) =
      hermiteTensor N r y idx := by
  have hc : Continuous fun z : Vec N =>
      ∏ j, (((y (idx j) : ℝ) : ℂ) + I * ((z (idx j) : ℝ) : ℂ)) := by fun_prop
  rw [hermiteTensor, ← map_sum_eq N r hr]
  exact (integral_map measurable_Sf.aemeasurable hc.aestronglyMeasurable).symm

lemma allLp_prodS (hr : (r : ℝ) ≠ 0) (idx : Fin r → Fin N) :
    AllLp (ρ N r) (fun x : Ω₂ N r =>
      ∏ i, (((Sf N r x.1 (idx i) : ℝ) : ℂ) + I * ((Sf N r x.2 (idx i) : ℝ) : ℂ))) := by
  have h : ∀ x : Ω₂ N r, ∏ i, (((Sf N r x.1 (idx i) : ℝ) : ℂ) + I * ((Sf N r x.2 (idx i) : ℝ) : ℂ))
      = ((Real.sqrt r ^ r : ℝ) : ℂ) * ∏ i, Am N r x (idx i) := by
    intro x
    rw [prod_Am]
    have : ((Real.sqrt r ^ r : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 (lt_of_le_of_ne (Nat.cast_nonneg r) hr.symm)
      exact_mod_cast (pow_pos this r).ne'
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]; rfl
  simp_rw [h]
  exact (AllLp.prod _ fun i _ => allLp_Am hr (idx i)).const_mul _

lemma part_a (hr : 1 ≤ r) (idx : Fin r → Fin N) :
    (μr N r)[fun X => ((∏ i, X i (idx i) : ℝ) : ℂ) |
        MeasurableSpace.comap (Sf N r) inferInstance] =ᵐ[μr N r]
      fun X => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ * hermiteTensor N r (Sf N r X) idx := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hm : MeasurableSpace.comap (Sf N r) inferInstance ≤
      (inferInstance : MeasurableSpace (Fin r → Vec N)) := measurable_Sf.comap_le
  set F : Ω₂ N r → ℂ := fun x =>
    ∏ i, (((Sf N r x.1 (idx i) : ℝ) : ℂ) + I * ((Sf N r x.2 (idx i) : ℝ) : ℂ)) with hF
  have hFint : Integrable F (ρ N r) := (allLp_prodS hr' idx).integrable
  have hg : (fun X => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ * hermiteTensor N r (Sf N r X) idx) =
      fun X => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ * ∫ Z, F (X, Z) ∂(μr N r) := by
    funext X; rw [← herm_eq idx hr]
  have hWint : Integrable (fun x : Ω₂ N r =>
      ∏ i, (((x.1 i (idx i) : ℝ) : ℂ) + I * ((x.2 i (idx i) : ℝ) : ℂ))) (ρ N r) :=
    (AllLp.prod _ fun i _ => allLp_W i (idx i)).integrable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ?_ ?_ ?_ ?_).symm
  · have : (fun X : Fin r → Vec N => ((∏ i, X i (idx i) : ℝ) : ℂ)) =
        fun X => ∏ i, ((X i (idx i) : ℝ) : ℂ) := by funext X; push_cast; rfl
    rw [this]
    refine (AllLp.prod (P := μr N r) _ fun i _ => ?_).integrable
    have hmp : MeasurePreserving (fun X : Fin r → Vec N => X i) (μr N r) (gaussVec N) :=
      measurePreserving_eval _ i
    exact (allLp_coord N (idx i)).comp_mp hmp
  · intro s _ _
    rw [hg]
    exact (hFint.integral_prod_left.const_mul _).integrableOn
  · rintro s ⟨C, hC, rfl⟩ _
    rw [setIntegral_eq_ind_mul _ measurable_Sf hC, setIntegral_eq_ind_mul _ measurable_Sf hC]
    -- left side
    have hL : ∫ X, C.indicator (fun _ => (1 : ℂ)) (Sf N r X) * ((∏ i, X i (idx i) : ℝ) : ℂ)
        ∂(μr N r) = ∫ x, (C ×ˢ Set.univ).indicator (fun _ => (1 : ℂ)) (mbar N r x) *
          ∏ i, (((x.1 i (idx i) : ℝ) : ℂ) + I * ((x.2 i (idx i) : ℝ) : ℂ)) ∂(ρ N r) := by
      rw [integral_prod _ (integrable_ind_mul hWint (measurable_mbar N r)
        (hC.prod MeasurableSet.univ))]
      congr 1; funext X
      rw [prod_mean idx X, ← integral_const_mul]
      congr 1; funext Z
      congr 1
      exact (ind_prod_univ C _ _).symm
    have hR : ∫ X, C.indicator (fun _ => (1 : ℂ)) (Sf N r X) *
        (((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ * hermiteTensor N r (Sf N r X) idx) ∂(μr N r) =
        ∫ x, (C ×ˢ Set.univ).indicator (fun _ => (1 : ℂ)) (mbar N r x) *
          ∏ i, Am N r x (idx i) ∂(ρ N r) := by
      rw [integral_prod _ (integrable_ind_mul (AllLp.prod _ fun i _ => allLp_Am hr' (idx i)).integrable
        (measurable_mbar N r) (hC.prod MeasurableSet.univ))]
      congr 1; funext X
      rw [← herm_eq idx hr, ← integral_const_mul, ← integral_const_mul]
      congr 1; funext Z
      rw [prod_Am]
      have : (C ×ˢ Set.univ).indicator (fun _ => (1 : ℂ)) (mbar N r (X, Z)) =
          C.indicator (fun _ => (1 : ℂ)) (Sf N r X) := by
        exact ind_prod_univ C _ _
      rw [this]
      rfl
    rw [hL, hR, setInt_c hr' idx _ (hC.prod MeasurableSet.univ)]
  · rw [hg]
    have hsm : StronglyMeasurable (fun y : Vec N => ∫ Z, ∏ i, (((y (idx i) : ℝ) : ℂ) +
        I * ((Sf N r Z (idx i) : ℝ) : ℂ)) ∂(μr N r)) := by
      apply StronglyMeasurable.integral_prod_right'
        (f := fun p : Vec N × (Fin r → Vec N) => ∏ i, (((p.1 (idx i) : ℝ) : ℂ) +
          I * ((Sf N r p.2 (idx i) : ℝ) : ℂ)))
      apply Continuous.stronglyMeasurable
      unfold Sf; fun_prop
    have : (fun X => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ * ∫ Z, F (X, Z) ∂(μr N r)) =
        (fun y => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ * ∫ Z, ∏ i, (((y (idx i) : ℝ) : ℂ) +
          I * ((Sf N r Z (idx i) : ℝ) : ℂ)) ∂(μr N r)) ∘ Sf N r := rfl
    rw [this]
    exact ((hsm.measurable.const_mul _).comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

end PartA


section Bounds

lemma generic_bound {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {ι : Type*} [Fintype ι] (f g : ι → Ω → ℂ) (a : ι → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hf : ∀ i, Integrable (f i) P) (hfg : ∀ i, P[f i | m] =ᵐ[P] fun x => c⁻¹ * g i x)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ i, a i * g i x) p P ≤ ‖c‖ₑ * eLpNorm (fun x => ∑ i, a i * f i x) p P := by
  have hF : (fun x => ∑ i, a i * f i x) = ∑ i, a i • f i := by
    funext x; simp [Finset.sum_apply]
  have h1 : P[fun x => ∑ i, a i * f i x | m] =ᵐ[P] fun x => ∑ i, a i * (c⁻¹ * g i x) := by
    rw [hF]
    refine (condExp_finsetSum (fun i _ => (hf i).smul (a i)) m).trans ?_
    have : ∀ i, P[a i • f i | m] =ᵐ[P] fun x => a i * (c⁻¹ * g i x) := by
      intro i
      filter_upwards [condExp_smul (a i) (f i) m, hfg i] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    filter_upwards [ae_all_iff.2 this] with x hx
    simp only [Finset.sum_apply, hx]
  have h2 : (fun x => ∑ i, a i * g i x) =ᵐ[P] c • P[fun x => ∑ i, a i * f i x | m] := by
    filter_upwards [h1] with x hx
    rw [Pi.smul_apply, hx, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [eLpNorm_congr_ae h2, eLpNorm_const_smul]
  gcongr
  exact eLpNorm_condExp_le_eLpNorm _ hp

lemma sqrt_pow_eq (r : ℕ) : Real.sqrt r ^ r = (r : ℝ) ^ ((r : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  ring_nf

lemma enorm_c (r : ℕ) : ‖((Real.sqrt r ^ r : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), sqrt_pow_eq]

lemma c_ne_zero {r : ℕ} (hr : 1 ≤ r) : ((Real.sqrt r ^ r : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 (by exact_mod_cast hr)
  exact_mod_cast (pow_pos this r).ne'

variable {N r : ℕ}

lemma part_b (hr : 1 ≤ r) (A : (Fin r → Fin N) → ℝ) (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun X : Fin r → Vec N => ∑ idx, (A idx : ℂ) * hermiteTensor N r (Sf N r X) idx)
        (ENNReal.ofReal q) (μr N r) ≤
      ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
        eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i))
          (ENNReal.ofReal q) (μr N r) := by
  have hq' : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hreal : eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i))
      (ENNReal.ofReal q) (μr N r) = eLpNorm (fun X : Fin r → Vec N =>
        ∑ idx, (A idx : ℂ) * ((∏ i, X i (idx i) : ℝ) : ℂ)) (ENNReal.ofReal q) (μr N r) := by
    refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun X => ?_)
    rw [← Complex.norm_real]
    push_cast; rfl
  rw [hreal, ← enorm_c r]
  refine generic_bound (MeasurableSpace.comap (Sf N r) inferInstance) (μr N r) _ _ _ _
    (c_ne_zero hr) (fun idx => ?_) (fun idx => part_a hr idx) _ hq'
  have : (fun X : Fin r → Vec N => ((∏ i, X i (idx i) : ℝ) : ℂ)) =
      fun X => ∏ i, ((X i (idx i) : ℝ) : ℂ) := by funext X; push_cast; rfl
  rw [this]
  refine (AllLp.prod (P := μr N r) _ fun i _ => ?_).integrable
  have hmp : MeasurePreserving (fun X : Fin r → Vec N => X i) (μr N r) (gaussVec N) :=
    measurePreserving_eval _ i
  exact (allLp_coord N (idx i)).comp_mp hmp

lemma part_d (hr : 1 ≤ r) (A : (Fin r → Fin N) → ℂ) (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun x : Ω₂ N r => cTensorEval A (Ybar N r x) (Zbar N r x)) (ENNReal.ofReal q) (ρ N r) ≤
      ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
        eLpNorm (fun x : Ω₂ N r =>
            ∑ idx, A idx * ∏ i, (((x.1 i (idx i) : ℝ) : ℂ) + I * ((x.2 i (idx i) : ℝ) : ℂ)))
          (ENNReal.ofReal q) (ρ N r) := by
  have hq' : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  rw [← enorm_c r]
  exact generic_bound (MeasurableSpace.comap (mbar N r) inferInstance) (ρ N r) _ _ _ _
    (c_ne_zero hr) (fun idx => (AllLp.prod _ fun i _ => allLp_W i (idx i)).integrable)
    (fun idx => part_c hr idx) _ hq'

end Bounds

end VSPSqrt.Lemma65Aux

open VSPSqrt MeasureTheory ProbabilityTheory Complex in
theorem solution (N r : ℕ) (hr : 1 ≤ r) :
    (∀ idx : Fin r → Fin N,
      (Measure.pi fun _ : Fin r => gaussVec N)[fun X => ((∏ i, X i (idx i) : ℝ) : ℂ) |
          MeasurableSpace.comap (fun X : Fin r → Vec N => (Real.sqrt r)⁻¹ • ∑ i, X i)
            inferInstance]
        =ᵐ[Measure.pi fun _ : Fin r => gaussVec N]
          fun X => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ *
            hermiteTensor N r ((Real.sqrt r)⁻¹ • ∑ i, X i) idx) ∧
    (∀ (A : (Fin r → Fin N) → ℝ) (q : ℝ), 1 ≤ q →
      eLpNorm (fun X : Fin r → Vec N =>
          ∑ idx, (A idx : ℂ) * hermiteTensor N r ((Real.sqrt r)⁻¹ • ∑ i, X i) idx)
          (ENNReal.ofReal q) (Measure.pi fun _ : Fin r => gaussVec N) ≤
        ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
          eLpNorm (fun X : Fin r → Vec N => ∑ idx, A idx * ∏ i, X i (idx i))
            (ENNReal.ofReal q) (Measure.pi fun _ : Fin r => gaussVec N)) ∧
    (∀ idx : Fin r → Fin N,
      ((Measure.pi fun _ : Fin r => gaussVec N).prod (Measure.pi fun _ : Fin r => gaussVec N))[
          fun YZ => ∏ i, ((YZ.1 i (idx i) : ℂ) + I * (YZ.2 i (idx i) : ℂ)) |
          MeasurableSpace.comap
            (fun YZ : (Fin r → Vec N) × (Fin r → Vec N) =>
              ((Real.sqrt r)⁻¹ • ∑ i, YZ.1 i, (Real.sqrt r)⁻¹ • ∑ i, YZ.2 i))
            inferInstance]
        =ᵐ[(Measure.pi fun _ : Fin r => gaussVec N).prod (Measure.pi fun _ : Fin r => gaussVec N)]
          fun YZ => ((Real.sqrt r ^ r : ℝ) : ℂ)⁻¹ *
            ∏ i, (((Real.sqrt r)⁻¹ • ∑ t, YZ.1 t) (idx i) +
              I * (((Real.sqrt r)⁻¹ • ∑ t, YZ.2 t) (idx i) : ℂ))) ∧
    (∀ (A : (Fin r → Fin N) → ℂ) (q : ℝ), 1 ≤ q →
      eLpNorm (fun YZ : (Fin r → Vec N) × (Fin r → Vec N) =>
          cTensorEval A ((Real.sqrt r)⁻¹ • ∑ t, YZ.1 t) ((Real.sqrt r)⁻¹ • ∑ t, YZ.2 t))
          (ENNReal.ofReal q)
          ((Measure.pi fun _ : Fin r => gaussVec N).prod (Measure.pi fun _ : Fin r => gaussVec N)) ≤
        ENNReal.ofReal ((r : ℝ) ^ ((r : ℝ) / 2)) *
          eLpNorm (fun YZ : (Fin r → Vec N) × (Fin r → Vec N) =>
              ∑ idx, A idx * ∏ i, ((YZ.1 i (idx i) : ℂ) + I * (YZ.2 i (idx i) : ℂ)))
            (ENNReal.ofReal q)
            ((Measure.pi fun _ : Fin r => gaussVec N).prod
              (Measure.pi fun _ : Fin r => gaussVec N))) := by
  refine ⟨fun idx => ?_, fun A q hq => ?_, fun idx => ?_, fun A q hq => ?_⟩
  · exact VSPSqrt.Lemma65Aux.part_a hr idx
  · exact VSPSqrt.Lemma65Aux.part_b hr A q hq
  · exact VSPSqrt.Lemma65Aux.part_c hr idx
  · exact VSPSqrt.Lemma65Aux.part_d hr A q hq
